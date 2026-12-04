//! A bounded canonical source formatter for Lean 4.
//!
//! Canolean parses Lean source with the pinned Lean 4.36.0 parser, derives
//! layout rules from Lean's grammar, verifies every remaining candidate layout
//! in an Aeneas-verified Rust core, and emits the globally optimal layout
//! defined by `Canolean/CanonicalLeanSource.lean`.
//!
//! Unsupported syntax is refused with an [`Error`] rather than formatted
//! heuristically.
//!
//! ```no_run
//! use canolean::Formatter;
//! use canolean::ext::{Extensions, VersoExtension};
//!
//! let mut formatter = Formatter::new()?
//!     .with_extensions(Extensions::new().with(VersoExtension::new()));
//! let formatted = formatter.format("def  answer:=42\n")?;
//! formatter.finish()?;
//! # Ok::<(), canolean::Error>(())
//! ```

pub mod ext;

mod canonical_core;
mod frontend;
mod fuzz;
mod grammar;
mod layout;
mod layout_core;
mod lexical;
mod obligations;
mod ranked;
mod ranked_core;
mod source;

#[cfg(test)]
mod regression;

use frontend::Frontend;
use layout::classify;
use source::Module;
use std::fmt;

/// Maximum input or formatted output size in UTF-8 bytes (1 MiB).
pub const MAX_SOURCE_BYTES: usize = 1_048_576;

/// Category of failure returned by [`Formatter`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// Lean could not parse the input, or an import could not be resolved.
    Parse,
    /// The input uses unsupported syntax, exceeds [`MAX_SOURCE_BYTES`], or
    /// its layout rules could not be certified.
    Unsupported,
    /// Dynamic-programming layout planning exceeded its state budget.
    Incomplete,
    /// The pinned Lean frontend helper failed to start or broke its protocol.
    Frontend,
}

/// Error returned when formatting fails or refuses an unsupported input.
#[derive(Debug)]
pub struct Error {
    /// Machine-readable error category.
    pub kind: ErrorKind,
    message: String,
}

impl Error {
    pub(crate) fn new(kind: ErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = match self.kind {
            ErrorKind::Parse => "parse",
            ErrorKind::Unsupported => "unsupported",
            ErrorKind::Incomplete => "incomplete",
            ErrorKind::Frontend => "frontend",
        };
        write!(f, "{kind}: {}", self.message)
    }
}

impl std::error::Error for Error {}

/// Result type used by Canolean's public API.
pub type Result<T> = std::result::Result<T, Error>;

/// Matches Lean's `String.crlfToLf`: replaces each `\r\n` with `\n` in one pass.
pub(crate) fn normalize_line_endings(source: &str) -> std::borrow::Cow<'_, str> {
    if source.contains("\r\n") {
        std::borrow::Cow::Owned(source.replace("\r\n", "\n"))
    } else {
        std::borrow::Cow::Borrowed(source)
    }
}

fn scalar_string(scalars: Vec<u32>) -> Result<String> {
    scalars
        .into_iter()
        .map(|scalar| {
            char::from_u32(scalar)
                .ok_or_else(|| Error::new(ErrorKind::Frontend, "invalid core Unicode scalar"))
        })
        .collect()
}

fn positional(guard: layout_core::Guard) -> bool {
    use layout_core::Guard;
    matches!(
        guard,
        Guard::ColGt | Guard::ColGe | Guard::ColEq | Guard::LineEq
    )
}

struct Prepared {
    original: Module,
    choices: Vec<Vec<String>>,
    pieces: Vec<canonical_core::Piece>,
    extensions: ext::Extensions,
    pinned_columns: Vec<(usize, usize)>,
}

impl Prepared {
    /// The module with the separators that may precede each item, the
    /// preferred one first.
    fn new(original: Module, choices: Vec<Vec<String>>, extensions: ext::Extensions) -> Self {
        let scalars = |text: &str| text.chars().map(u32::from).collect::<Vec<_>>();
        let pieces = choices
            .iter()
            .enumerate()
            .map(|(index, choices)| canonical_core::Piece {
                flat: scalars(&choices[0]),
                broken: choices.get(1).map(|text| scalars(text)),
                item: original
                    .items
                    .get(index)
                    .map(|item| scalars(&item.text))
                    .unwrap_or_default(),
            })
            .collect();
        Self {
            original,
            choices,
            pieces,
            extensions,
            pinned_columns: Vec::new(),
        }
    }

    /// The layout rules of the module: those derived from Lean's grammar,
    /// then those that keep its items apart. They depend on the module's
    /// contents only, not on the separators chosen for it.
    fn rules(&self) -> Result<Vec<obligations::Clause>> {
        let grammar = &self.original.grammar;
        let items = &self.original.items;
        // The item holding each token, followed by the end of the file.
        let mut tokens: Vec<_> = (0..items.len())
            .filter(|&index| items[index].kind == source::ItemKind::Token)
            .collect();
        tokens.push(items.len());
        let mut clauses = obligations::analyze(
            grammar,
            &self.original.tree,
            &tokens,
            &self.original.reading,
            items,
            &self.extensions,
            &self.pinned_columns,
        )?;
        // The token table Lean read each item with. A comment is read
        // without one.
        let reading = &self.original.reading;
        let mut read =
            obligations::grammars(&self.original.tree, reading, &self.extensions)?.into_iter();
        let tables: Vec<_> = items
            .iter()
            .map(|item| match item.kind {
                source::ItemKind::Token => read
                    .next()
                    .map_or(&grammar.tokens, |index| &reading.grammars[index].tokens),
                _ => &grammar.tokens,
            })
            .collect();
        let lexical = lexical::clauses(items, &clauses, grammar, &tables);
        clauses.extend(lexical);
        Ok(clauses)
    }

    /// Every layout rule described with the items it concerns, and whether it
    /// is proved for every candidate layout.
    fn report(&self, clauses: &[obligations::Clause]) -> Vec<(bool, String)> {
        let Some(limits) = layout_core::bounds(&self.pieces) else {
            return vec![(false, "column arithmetic overflow".to_owned())];
        };
        let text = |item: usize| match self.original.items.get(item) {
            Some(item) => item.text.lines().next().unwrap_or_default().to_owned(),
            None => "<end of file>".to_owned(),
        };
        // The separators the layouts may put before an item.
        let gap = |item: usize| match self.choices.get(item) {
            Some(choices) => format!("{choices:?}"),
            None => String::new(),
        };
        let describe = |atom: &layout_core::Atom| {
            let guard = format!("{}{:?}", if atom.expect { "" } else { "not " }, atom.guard);
            let token = format!("`{}` {}", text(atom.token), gap(atom.token));
            if atom.guard == layout_core::Guard::ColIs {
                return match atom.anchor {
                    Some(col) => format!("{guard}({col}) at {token}"),
                    None => format!("{guard} at {token} with no target column"),
                };
            }
            match (positional(atom.guard), atom.anchor) {
                (true, Some(anchor)) => format!(
                    "{guard} at {token} against `{}` {}{}",
                    text(anchor),
                    gap(anchor),
                    if atom.after_break {
                        " when it follows a line break"
                    } else {
                        ""
                    }
                ),
                (true, None) => format!("{guard} at {token} with no saved position"),
                (false, Some(anchor)) => format!("{guard} between `{}` and {token}", text(anchor)),
                (false, None) => format!("{guard} before {token} at the start of the file"),
            }
        };
        clauses
            .iter()
            .map(|clause| {
                let proved = clause
                    .atoms
                    .iter()
                    .any(|atom| layout_core::holds(&self.pieces, &limits, atom));
                let atoms: Vec<_> = clause.atoms.iter().map(describe).collect();
                let rule = if atoms.is_empty() {
                    clause.origin.clone()
                } else {
                    format!("{}: {}", clause.origin, atoms.join(" or "))
                };
                (proved, rule)
            })
            .collect()
    }

    /// Removes break options that some layout rule cannot tolerate, so that
    /// every remaining candidate layout satisfies the rules. A wrapped token
    /// that must stay to the right of a saved position is kept on its line
    /// when the position's column is not known to be smaller. The result
    /// depends only on the module's contents.
    fn repair(&mut self, clauses: &[obligations::Clause]) {
        // Clauses already found to be beyond repair are not retried.
        let mut hopeless = vec![false; clauses.len()];
        loop {
            let Some(limits) = layout_core::bounds(&self.pieces) else {
                return;
            };
            let unproved = clauses.iter().enumerate().position(|(index, clause)| {
                !hopeless[index]
                    && !clause
                        .atoms
                        .iter()
                        .any(|atom| layout_core::holds(&self.pieces, &limits, atom))
            });
            let Some(index) = unproved else {
                return;
            };
            let atoms = clauses[index].atoms.clone();
            if !atoms.iter().any(|atom| self.tighten(&limits, atom)) {
                hopeless[index] = true;
            }
        }
    }

    fn atom_holds(&self, atom: &layout_core::Atom) -> bool {
        layout_core::bounds(&self.pieces)
            .is_some_and(|limits| layout_core::holds(&self.pieces, &limits, atom))
    }

    /// Whether the text from item `from` through item `to` can pass column
    /// 100 when no gap in between breaks.
    fn may_overflow(&self, start: usize, from: usize, to: usize) -> bool {
        let mut column = start;
        for (offset, piece) in self.pieces[from..=to].iter().enumerate() {
            let width = |text: &[u32], column: usize| match layout_core::tail(text) {
                Some(width) => width,
                None => column + text.len(),
            };
            if offset != 0 {
                column = width(&piece.flat, column);
            }
            column = width(&piece.item, column);
            if column > 100 {
                return true;
            }
        }
        false
    }

    /// Records the separators of a piece whose options were changed.
    fn refresh(&mut self, piece: usize) {
        self.choices[piece] = std::iter::once(&self.pieces[piece].flat)
            .chain(&self.pieces[piece].broken)
            .map(|text| {
                text.iter()
                    .filter_map(|&scalar| char::from_u32(scalar))
                    .collect()
            })
            .collect();
    }

    /// Removes the break options between two items that must stay on one
    /// line, if that is enough to keep them there.
    fn join(&mut self, atom: &layout_core::Atom) -> bool {
        let (Some(from), to) = (atom.anchor, atom.token) else {
            return false;
        };
        if from >= to || to >= self.pieces.len() {
            return false;
        }
        let removed: Vec<(usize, Vec<u32>)> = (from + 1..=to)
            .filter_map(|piece| {
                self.pieces[piece]
                    .broken
                    .take()
                    .map(|broken| (piece, broken))
            })
            .collect();
        if self.atom_holds(atom) {
            for (piece, _) in removed {
                self.refresh(piece);
            }
            return true;
        }
        for (piece, broken) in removed {
            self.pieces[piece].broken = Some(broken);
        }
        false
    }

    /// Changes break options so that a token which must stay to the right of
    /// a saved position does, in every layout. If the text may need wrapping,
    /// the position's token is put at the start of a line, where its column
    /// is known; breaks that still violate the rule are then removed.
    fn tighten(&mut self, limits: &[layout_core::Columns], atom: &layout_core::Atom) -> bool {
        use layout_core::Guard;
        if atom.guard == Guard::Linebreak && !atom.expect {
            return self.join(atom);
        }
        if !matches!(atom.guard, Guard::ColGt | Guard::ColGe) || !atom.expect {
            return false;
        }
        let (Some(from), to) = (atom.anchor, atom.token) else {
            return false;
        };
        if from >= to || to >= self.pieces.len() || from >= limits.len() {
            return false;
        }
        let saved = (
            self.pieces[from].flat.clone(),
            self.pieces[from].broken.clone(),
        );
        let can_promote = !atom.after_break && saved.1.is_some();
        let anchored = can_promote && self.may_overflow(limits[from].low, from, to);
        let attempts = if anchored {
            vec![true, false]
        } else if can_promote {
            vec![false, true]
        } else {
            vec![false]
        };
        for promote in attempts {
            self.pieces[from].flat = saved.0.clone();
            self.pieces[from].broken = saved.1.clone();
            if promote {
                self.pieces[from].flat = saved.1.clone().unwrap_or_default();
                self.pieces[from].broken = None;
            }
            // Remove breaks nearest the token first until the rule holds.
            let mut removed = Vec::new();
            let mut candidates: Vec<usize> = (from + 1..=to).rev().collect();
            if atom.after_break {
                candidates.push(from);
            }
            let mut holds = self.atom_holds(atom);
            for piece in candidates {
                if holds {
                    break;
                }
                if let Some(broken) = self.pieces[piece].broken.take() {
                    removed.push((piece, broken));
                    holds = self.atom_holds(atom);
                }
            }
            if !holds {
                for (piece, broken) in removed {
                    self.pieces[piece].broken = Some(broken);
                }
                continue;
            }
            // Give back the breaks that turn out not to matter.
            let mut changed: Vec<usize> = promote.then_some(from).into_iter().collect();
            for (piece, broken) in removed {
                self.pieces[piece].broken = Some(broken);
                if !self.atom_holds(atom) {
                    self.pieces[piece].broken = None;
                    changed.push(piece);
                }
            }
            for piece in changed {
                self.refresh(piece);
            }
            return true;
        }
        self.pieces[from].flat = saved.0;
        self.pieces[from].broken = saved.1;
        false
    }

    /// Whether every candidate layout satisfies every rule. This is the
    /// decision the proofs are about; everything before it only prepares its
    /// arguments.
    fn verified(&self, clauses: &[obligations::Clause]) -> bool {
        let atoms: Vec<_> = clauses.iter().map(|clause| clause.atoms.clone()).collect();
        layout_core::verified(&self.pieces, &atoms)
    }

    /// Proves that every candidate layout satisfies the module's layout
    /// rules, after removing the break options that cannot. Fails when that
    /// cannot be proved.
    fn certify(&mut self, clauses: &[obligations::Clause]) -> Result<()> {
        self.repair(clauses);
        if self.verified(clauses) {
            return Ok(());
        }
        let rule = self
            .report(clauses)
            .into_iter()
            .find(|(proved, _)| !proved)
            .map(|(_, rule)| rule)
            .unwrap_or_else(|| "internal disagreement between rule checks".to_owned());
        Err(Error::new(
            ErrorKind::Unsupported,
            format!("cannot guarantee that every layout parses as the input does: {rule}"),
        ))
    }

    /// Certifies a repaired piece slice and constructs a cover certificate
    /// proving via `layout_core::cover_verified` that the emitted layout is
    /// globally canonical over all accepted layouts of the unmodified
    /// `BoundaryRole` pieces.
    fn certify_and_emit(
        &mut self,
        clauses: &[obligations::Clause],
    ) -> Result<(Vec<u32>, Vec<bool>)> {
        let original: Vec<_> = self.pieces.iter().map(layout_core::copy_piece).collect();
        self.certify(clauses)?;
        let clause_atoms: Vec<Vec<layout_core::Atom>> =
            clauses.iter().map(|clause| clause.atoms.clone()).collect();
        let necessary: Vec<Vec<layout_core::Atom>> = clauses
            .iter()
            .filter(|clause| clause.necessary)
            .map(|clause| clause.atoms.clone())
            .collect();

        // Fast path: if repair changed nothing, a single Kept step suffices.
        let unchanged = original
            .iter()
            .zip(&self.pieces)
            .all(|(o, r)| layout_core::refines_piece(o, r) == 1);
        if unchanged {
            let rows = ranked::plan(&self.pieces)?;
            let (scalars, bits) = ranked_core::emit(&self.pieces, &rows).ok_or_else(|| {
                Error::new(
                    ErrorKind::Frontend,
                    "ranked layout certificate did not verify",
                )
            })?;
            let steps = [layout_core::CoverStep {
                tag: 0,
                arg0: 0,
                arg1: 0,
                arg2: 0,
            }];
            if !layout_core::cover_verified(
                &original,
                &self.pieces,
                &rows,
                &bits,
                &necessary,
                &[],
                &steps,
            ) {
                return Err(Error::new(
                    ErrorKind::Frontend,
                    "cover certificate did not verify",
                ));
            }
            return Ok((scalars, bits));
        }

        // Branch-and-bound: build a verified cover over `original`. If a
        // non-refuted sub-box turns out to be admissible and outranks the
        // heuristic repair box, switch to it as the winner and re-verify.
        let mut repaired: Vec<_> = self.pieces.iter().map(layout_core::copy_piece).collect();
        let mut plan_budget = 40_000_000usize;
        for _attempt in 0..16 {
            let rows = ranked::plan(&repaired)?;
            let (scalars, bits) = ranked_core::emit(&repaired, &rows).ok_or_else(|| {
                Error::new(
                    ErrorKind::Frontend,
                    "ranked layout certificate did not verify",
                )
            })?;
            let winner_lf = layout_core::winner_linefeeds(&repaired, &bits);
            let mut search = CoverSearch {
                repaired: &repaired,
                winner_score: rows[0][0],
                winner_lf: &winner_lf,
                clause_atoms: &clause_atoms,
                necessary: &necessary,
                tables: Vec::new(),
                steps: Vec::new(),
                budget: 1024,
                plan_budget: &mut plan_budget,
            };
            match search.run(&original, None)? {
                CoverOutcome::Verified(_) => {
                    if !layout_core::cover_verified(
                        &original,
                        &repaired,
                        &rows,
                        &bits,
                        &necessary,
                        &search.tables,
                        &search.steps,
                    ) {
                        return Err(Error::new(
                            ErrorKind::Frontend,
                            "cover certificate did not verify",
                        ));
                    }
                    self.pieces = repaired;
                    for piece in 0..self.pieces.len() {
                        self.refresh(piece);
                    }
                    return Ok((scalars, bits));
                }
                CoverOutcome::BetterWinner(better) => {
                    repaired = better;
                }
                CoverOutcome::Unverified => {
                    return Err(Error::new(
                        ErrorKind::Unsupported,
                        "cannot guarantee that removing break options preserves the canonical minimum",
                    ));
                }
            }
        }
        Err(Error::new(
            ErrorKind::Unsupported,
            "cannot guarantee that removing break options preserves the canonical minimum",
        ))
    }
}

enum CoverOutcome {
    Verified(usize),
    BetterWinner(Vec<canonical_core::Piece>),
    Unverified,
}

fn winner_strictly_better_lf(a: &[bool], b: &[bool]) -> bool {
    for (&x, &y) in a.iter().zip(b) {
        if x != y {
            return !x && y;
        }
    }
    false
}

fn clause_touches(clause: &[layout_core::Atom], k: usize) -> bool {
    clause.iter().any(|atom| {
        if atom.guard == layout_core::Guard::ColIs {
            k <= atom.token
        } else {
            match atom.anchor {
                Some(anchor) => anchor <= k && k <= atom.token,
                None => k == atom.token,
            }
        }
    })
}

fn find_refuting_clause(
    current: &[canonical_core::Piece],
    limits: &[layout_core::Columns],
    necessary: &[Vec<layout_core::Atom>],
    hint: Option<usize>,
) -> Option<usize> {
    if let Some(k) = hint {
        for (w, clause) in necessary.iter().enumerate() {
            if clause_touches(clause, k) && layout_core::refuted(current, limits, clause) {
                return Some(w);
            }
        }
    }
    necessary
        .iter()
        .position(|clause| layout_core::refuted(current, limits, clause))
}

fn first_flexible_in_clause(
    current: &[canonical_core::Piece],
    clause: &[layout_core::Atom],
) -> Option<usize> {
    for atom in clause {
        if atom.guard == layout_core::Guard::ColIs {
            if atom.token < current.len() {
                for k in (0..=atom.token).rev() {
                    if current[k].broken.is_some() {
                        return Some(k);
                    }
                }
            }
            continue;
        }
        if let Some(anchor) = atom.anchor {
            if atom.token < current.len() && anchor < atom.token {
                for k in (anchor + 1..=atom.token).rev() {
                    if current[k].broken.is_some() {
                        return Some(k);
                    }
                }
            }
            if anchor < current.len() && current[anchor].broken.is_some() {
                return Some(anchor);
            }
        }
        if atom.token < current.len() && current[atom.token].broken.is_some() {
            return Some(atom.token);
        }
    }
    None
}

struct CoverSearch<'a> {
    repaired: &'a [canonical_core::Piece],
    winner_score: canonical_core::Score,
    winner_lf: &'a [bool],
    clause_atoms: &'a [Vec<layout_core::Atom>],
    necessary: &'a [Vec<layout_core::Atom>],
    tables: Vec<Vec<Vec<canonical_core::Score>>>,
    steps: Vec<layout_core::CoverStep>,
    budget: usize,
    plan_budget: &'a mut usize,
}

impl CoverSearch<'_> {
    fn first_pruned_flexible(&self, current: &[canonical_core::Piece]) -> Option<usize> {
        (0..current.len()).find(|&k| {
            current[k].broken.is_some()
                && matches!(
                    layout_core::refines_piece(&current[k], &self.repaired[k]),
                    2 | 3
                )
        })
    }

    fn first_unproved_flexible(
        &self,
        current: &[canonical_core::Piece],
        limits: &[layout_core::Columns],
        hint: Option<usize>,
    ) -> Option<usize> {
        for clauses in [self.necessary, self.clause_atoms] {
            for clause in clauses {
                if hint.is_some_and(|k| !clause_touches(clause, k))
                    || clause
                        .iter()
                        .any(|atom| layout_core::holds(current, limits, atom))
                {
                    continue;
                }
                if let Some(k) = first_flexible_in_clause(current, clause) {
                    return Some(k);
                }
            }
        }
        None
    }

    fn pick_split(
        &self,
        current: &[canonical_core::Piece],
        limits: &[layout_core::Columns],
        contains_repaired: bool,
        last_split: Option<usize>,
    ) -> Option<usize> {
        // 1. On the spine leading to `repaired`, split linearly on boundaries
        //    pruned in `repaired`.
        if contains_repaired && let Some(k) = self.first_pruned_flexible(current) {
            return Some(k);
        }
        // 2. Off-spine, target unproved clauses touching the most recent split
        //    first (preferring necessary clauses), so unrelated repaired
        //    regions do not multiply the search tree.
        if last_split.is_some()
            && let Some(k) = self.first_unproved_flexible(current, limits, last_split)
        {
            return Some(k);
        }
        // 3. Otherwise, split on any unproved clause, then any remaining
        //    `repaired`-pruned boundary, then the earliest flexible boundary
        //    where `winner_lf` is false to separate by `breakCode`.
        self.first_unproved_flexible(current, limits, None)
            .or_else(|| self.first_pruned_flexible(current))
            .or_else(|| {
                (0..current.len()).find(|&k| current[k].broken.is_some() && !self.winner_lf[k])
            })
            .or_else(|| (0..current.len()).find(|&k| current[k].broken.is_some()))
    }

    fn push_step(&mut self, tag: u8, arg0: usize) -> usize {
        let idx = self.steps.len();
        self.steps.push(layout_core::CoverStep {
            tag,
            arg0,
            arg1: 0,
            arg2: 0,
        });
        idx
    }

    fn run(
        &mut self,
        current: &[canonical_core::Piece],
        last_split: Option<usize>,
    ) -> Result<CoverOutcome> {
        if self.budget == 0 {
            return Ok(CoverOutcome::Unverified);
        }
        self.budget -= 1;

        // Leaf 0: exact match with `repaired`.
        if current
            .iter()
            .zip(self.repaired)
            .all(|(a, b)| layout_core::refines_piece(a, b) == 1)
        {
            return Ok(CoverOutcome::Verified(self.push_step(0, 0)));
        }

        let Some(limits) = layout_core::bounds(current) else {
            return Ok(CoverOutcome::Unverified);
        };

        // On the spine containing `repaired`, the box cannot be refuted or
        // dominated, so split immediately without running DP.
        let contains_repaired = current
            .iter()
            .zip(self.repaired)
            .all(|(c, r)| layout_core::refines_piece(c, r) != 0);

        if !contains_repaired {
            // Leaf 1: refuted by a necessary clause.
            if let Some(w) = find_refuting_clause(current, &limits, self.necessary, last_split) {
                return Ok(CoverOutcome::Verified(self.push_step(1, w)));
            }

            // Leaf 2: check if `current` is strictly dominated by `winner`.
            let plan_cost = current.len().saturating_mul(ranked_core::COLUMNS);
            if *self.plan_budget < plan_cost {
                return Ok(CoverOutcome::Unverified);
            }
            *self.plan_budget -= plan_cost;
            let rows = ranked::plan(current)?;
            let bound = rows[0][0];
            let dominated = canonical_core::score_less(self.winner_score, bound)
                || (self.winner_score == bound
                    && layout_core::breaks_strictly_worse(self.winner_lf, current));
            if dominated {
                if self.tables.len().saturating_mul(current.len()) >= 2_000_000 {
                    return Ok(CoverOutcome::Unverified);
                }
                let table_idx = self.tables.len();
                self.tables.push(rows);
                return Ok(CoverOutcome::Verified(self.push_step(2, table_idx)));
            }

            // If `current` is already verified admissible and its best layout
            // strictly outranks the current winner, switch to `current`.
            if layout_core::verified(current, self.clause_atoms)
                && let Some((_, cand_bits)) = ranked_core::emit(current, &rows)
            {
                let cand_lf = layout_core::winner_linefeeds(current, &cand_bits);
                let cand_better = canonical_core::score_less(bound, self.winner_score)
                    || (bound == self.winner_score
                        && winner_strictly_better_lf(&cand_lf, self.winner_lf));
                if cand_better {
                    return Ok(CoverOutcome::BetterWinner(
                        current.iter().map(layout_core::copy_piece).collect(),
                    ));
                }
            }
        }

        // Internal node 3: split on a flexible boundary.
        let Some(k) = self.pick_split(current, &limits, contains_repaired, last_split) else {
            return Ok(CoverOutcome::Unverified);
        };
        let idx = self.push_step(3, k);

        let flat_box = layout_core::fix_piece(current, k, false);
        let flat_idx = match self.run(&flat_box, Some(k))? {
            CoverOutcome::Verified(child) => child,
            other => return Ok(other),
        };

        let broken_box = layout_core::fix_piece(current, k, true);
        let broken_idx = match self.run(&broken_box, Some(k))? {
            CoverOutcome::Verified(child) => child,
            other => return Ok(other),
        };

        self.steps[idx].arg1 = flat_idx;
        self.steps[idx].arg2 = broken_idx;
        Ok(CoverOutcome::Verified(idx))
    }
}

/// Resolves the bundled Lean toolchain's `lib/lean` directory for import grouping.
#[doc(hidden)]
pub fn bundled_libdir() -> Option<std::path::PathBuf> {
    frontend::resolve_bundled_libdir()
}

/// Persistent handle to the pinned Lean 4.36.0 frontend helper.
///
/// Reusing a `Formatter` across files with the same resolved imports avoids
/// reloading their Lean environment. Call [`Formatter::finish`] to shut down
/// the helper cleanly and propagate any exit error.
pub struct Formatter {
    frontend: Frontend,
    extensions: ext::Extensions,
}

impl Formatter {
    /// Starts a formatter using only Lean's bundled toolchain libraries.
    pub fn new() -> Result<Self> {
        Self::with_context(false)
    }

    /// In bundled-only mode, unresolved imports remain in the syntax but do not
    /// contribute parser extensions. Results are relative to that reduced context.
    pub fn with_context(bundled_only: bool) -> Result<Self> {
        Ok(Self {
            frontend: Frontend::start(bundled_only)?,
            extensions: ext::Extensions::new(),
        })
    }

    /// Loads project imports from `search_paths` (in addition to the bundled
    /// Lean toolchain) and extracts grammar skeletons on demand for non-bundled
    /// parsers in force.
    pub fn with_search_path(search_paths: &[std::path::PathBuf]) -> Result<Self> {
        Ok(Self {
            frontend: Frontend::start_with_search_path(false, search_paths)?,
            extensions: ext::Extensions::new(),
        })
    }

    /// Attaches driver-level opaque-node extensions (such as [`ext::VersoExtension`]).
    pub fn with_extensions(mut self, extensions: ext::Extensions) -> Self {
        self.frontend.set_extensions(extensions.clone());
        self.extensions = extensions;
        self
    }

    /// Formats `source`. The output is not parsed: it is emitted only when
    /// every candidate layout is proved to meet the layout rules derived from
    /// Lean's grammar for this module, and any removed break options are
    /// verified by `layout_core::cover_verified` to preserve the global
    /// canonical minimum.
    pub fn format(&mut self, source: &str) -> Result<String> {
        let mut prepared = self.prepare(source)?;
        let clauses = prepared.rules()?;
        let (scalars, _) = prepared.certify_and_emit(&clauses)?;
        let output = scalar_string(scalars)?;
        if output.len() > MAX_SOURCE_BYTES {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "canonical output exceeds the supported source-size limit",
            ));
        }
        Ok(output)
    }

    fn module(&mut self, source: &str) -> Result<Module> {
        if source.len() > MAX_SOURCE_BYTES {
            return Err(Error::new(
                ErrorKind::Unsupported,
                format!("source exceeds {MAX_SOURCE_BYTES} UTF-8 bytes"),
            ));
        }
        let parsed = self.frontend.parse(source)?;
        Module::from_parsed(source, parsed)
    }

    fn prepare(&mut self, source: &str) -> Result<Prepared> {
        let original = self.module(source)?;
        let code_roles = classify(
            &original.tree,
            original.token_count(),
            &original.grammar,
            &self.extensions,
        )?;
        let choices: Vec<_> = original
            .roles(&code_roles)
            .into_iter()
            .map(|role| role.separators(original.items.is_empty()))
            .collect();
        let mut prepared = Prepared::new(original, choices, self.extensions.clone());
        if !self.extensions.is_empty() {
            let source_cols = prepared.original.source_columns();
            let token_items: Vec<usize> = prepared
                .original
                .items
                .iter()
                .enumerate()
                .filter_map(|(idx, item)| (item.kind == source::ItemKind::Token).then_some(idx))
                .collect();
            let opaques = obligations::opaque_nodes(&prepared.original.tree, &self.extensions);
            if !opaques.is_empty() {
                let mut ctx = ext::ExtensionContext::new(&mut self.frontend);
                let mut limits = layout_core::bounds(&prepared.pieces);
                for (token_idx, stx) in opaques {
                    let Some(&item_idx) = token_items.get(token_idx) else {
                        continue;
                    };
                    let target_col = limits
                        .as_ref()
                        .and_then(|bounds| bounds.get(item_idx))
                        .and_then(|bounds| (bounds.low == bounds.high).then_some(bounds.low));
                    if let Some(formatted) = self.extensions.format_opaque(
                        stx,
                        &prepared.original.items[item_idx].text,
                        source_cols[item_idx],
                        target_col,
                        &mut ctx,
                    )? {
                        if formatted.pin_column {
                            let col = target_col.ok_or_else(|| {
                                Error::new(
                                    ErrorKind::Unsupported,
                                    "extension requested column pin at a variable-column position",
                                )
                            })?;
                            prepared.pinned_columns.push((item_idx, col));
                        }
                        prepared.pieces[item_idx].item =
                            formatted.text.chars().map(u32::from).collect();
                        prepared.original.items[item_idx].text = formatted.text;
                        limits = layout_core::bounds(&prepared.pieces);
                    }
                }
            }
        }
        Ok(prepared)
    }

    /// The module with the separators it is written with and no others. The
    /// formatter never lays a module out this way. Tests start from it to
    /// check the layout rules on syntax the formatter does not support.
    fn as_written(&mut self, source: &str) -> Result<Prepared> {
        let original = self.module(source)?;
        let choices = original.gaps.iter().map(|gap| vec![gap.clone()]).collect();
        Ok(Prepared::new(original, choices, self.extensions.clone()))
    }

    /// Every layout rule of the module, each described with the items it
    /// concerns and whether it is proved for every candidate layout. The
    /// module is certified when all are.
    #[doc(hidden)]
    pub fn layout_rules(&mut self, source: &str) -> Result<Vec<(bool, String)>> {
        let mut prepared = self.prepare(source)?;
        let clauses = prepared.rules()?;
        prepared.repair(&clauses);
        Ok(prepared.report(&clauses))
    }

    /// The same for the module as it is written, whether or not the
    /// formatter supports its syntax: each rule, and whether the input's own
    /// layout meets it.
    #[cfg(test)]
    pub(crate) fn written_layout_rules(&mut self, source: &str) -> Result<Vec<(bool, String)>> {
        let prepared = self.as_written(source)?;
        let clauses = prepared.rules()?;
        Ok(prepared.report(&clauses))
    }

    /// Whether Lean reads `output` as the same module as `source`. The
    /// formatter never calls this; tests use it to check the layout rules
    /// against the real parser.
    #[doc(hidden)]
    pub fn reparses_identically(&mut self, source: &str, output: &str) -> Result<bool> {
        let original = Module::from_parsed(source, self.frontend.parse(source)?)?;
        self.reads_as(&original, output)
    }

    /// Whether Lean reads `output` as the module `original`.
    pub(crate) fn reads_as(&mut self, original: &Module, output: &str) -> Result<bool> {
        let formatted = match self.frontend.parse(output) {
            Ok(parsed) => Module::from_parsed(output, parsed)?,
            Err(error) if matches!(error.kind, ErrorKind::Parse | ErrorKind::Unsupported) => {
                return Ok(false);
            }
            Err(error) => return Err(error),
        };
        Ok(original.same_contents(&formatted))
    }

    /// Candidate layouts of a certified module, for testing the layout rules
    /// against the real parser: no break taken, every break taken, then
    /// pseudo-random mixtures derived from `seed`.
    #[doc(hidden)]
    pub fn candidate_layouts(
        &mut self,
        source: &str,
        seed: u64,
        count: usize,
    ) -> Result<Vec<String>> {
        let mut prepared = self.prepare(source)?;
        let clauses = prepared.rules()?;
        prepared.certify(&clauses)?;
        let mut state = seed | 1;
        let mut layouts = Vec::with_capacity(count);
        for sample in 0..count {
            // Break densities from sparse to dense.
            let threshold = match sample {
                0 => 0,
                1 => 100,
                _ => [50, 10, 90, 30, 70][sample % 5],
            };
            let mut scalars = Vec::new();
            for piece in &prepared.pieces {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let gap = match &piece.broken {
                    Some(broken) if state % 100 < threshold => broken,
                    _ => &piece.flat,
                };
                scalars.extend_from_slice(gap);
                scalars.extend_from_slice(&piece.item);
            }
            layouts.push(scalar_string(scalars)?);
        }
        Ok(layouts)
    }

    /// Closes the Lean frontend helper cleanly and checks its exit status.
    pub fn finish(self) -> Result<()> {
        self.frontend.finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn measure(text: &str) -> canonical_core::Score {
        canonical_core::measure(&text.chars().map(u32::from).collect::<Vec<_>>()).unwrap()
    }

    #[test]
    fn width_counts_unicode_scalars_not_bytes_or_display_cells() {
        let text = format!("{}{}", "α".repeat(99), "界");
        let rank = measure(&text);
        assert_eq!(rank.overflow, 0);
        let text = format!("{}a\u{301}", "x".repeat(99));
        let rank = measure(&text);
        assert_eq!(rank.overflow, 1);
    }

    #[test]
    fn rank_prioritizes_overflow_before_linefeeds() {
        let better = canonical_core::Score {
            overflow: 0,
            linefeeds: 10,
        };
        let worse = canonical_core::Score {
            overflow: 1,
            linefeeds: 0,
        };
        assert!(canonical_core::score_less(better, worse));
        assert!(!canonical_core::score_less(worse, better));
    }

    #[test]
    fn exhaustive_oracle_rejects_mismatched_admissibility_and_out_of_range_indices() {
        let pieces = [canonical_core::Piece {
            flat: vec![],
            broken: Some(vec![10]),
            item: vec![],
        }];
        assert!(canonical_core::search(&pieces, &[true]).is_none());
        assert!(canonical_core::render(&pieces, 2).is_none());
        assert_eq!(canonical_core::layout_count(&pieces, 1), None);
        assert_eq!(
            canonical_core::search(&pieces, &[false, false])
                .unwrap()
                .map(|winner| winner.index),
            None
        );
    }
}
