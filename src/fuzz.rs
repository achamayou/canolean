//! Tests the layout rules against the real parser. Nothing here runs when
//! formatting.
//!
//! The rules claim that Lean reads a module the same way under any whitespace
//! that satisfies them. To test more than the formatter's own layouts, the
//! separators are mutated at random; a mutation is kept only if the rules
//! still certify every candidate layout. Lean must then accept layouts drawn
//! from the mutated candidates. A rejection is a rule the model is missing.
//!
//! The rules marked necessary claim the converse: Lean reads no layout that
//! breaks one as the input. Such a rule is broken on purpose, and Lean must
//! then not read the layout as the input. A layout it does read is a rule
//! that asks for more than Lean does.

use crate::layout_core::{Atom, Guard};
use crate::{Error, ErrorKind, Formatter, Prepared, Result, scalar_string};

#[doc(hidden)]
#[derive(Debug, Default)]
pub struct FuzzReport {
    /// Mutations the rules allowed.
    pub kept: usize,
    /// Mutations the rules refused.
    pub refused: usize,
    /// Layouts Lean was asked to read.
    pub layouts: usize,
    /// Layouts the rules allowed and Lean did not read as the input, each
    /// with the mutations needed to reproduce it.
    pub failures: Vec<String>,
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % bound as u64) as usize
    }
}

#[derive(Clone)]
struct Mutation {
    piece: usize,
    flat: Vec<u32>,
    broken: Option<Vec<u32>>,
}

fn scalars(text: &str) -> Vec<u32> {
    text.chars().map(u32::from).collect()
}

fn text(scalars: &[u32]) -> String {
    scalars
        .iter()
        .filter_map(|&scalar| char::from_u32(scalar))
        .collect()
}

fn indented(lines: usize, indent: usize) -> Vec<u32> {
    scalars(&format!("{}{}", "\n".repeat(lines), " ".repeat(indent)))
}

impl Prepared {
    /// A random change to one separator, or `None` if none applies.
    fn mutation(&self, random: &mut Random) -> Option<Mutation> {
        let piece = 1 + random.below(self.pieces.len().saturating_sub(2).max(1));
        let current = self.pieces.get(piece)?;
        let breaks = |text: &[u32]| text.contains(&10);
        let lines = current
            .flat
            .iter()
            .filter(|&&scalar| scalar == 10)
            .count()
            .max(1);
        let indent = random.below(13);
        let (flat, broken) = match (random.below(7), breaks(&current.flat), &current.broken) {
            // Join two tokens, or separate them.
            (0, false, None) if !current.flat.is_empty() => (Vec::new(), None),
            (1, false, None) if current.flat.is_empty() => (scalars(" "), None),
            // Allow a break where there was none, or force one.
            (2, false, None) => (current.flat.clone(), Some(indented(1, indent))),
            (3, false, _) => (indented(1, indent), None),
            // Move a line start, or remove the break.
            (4, true, None) => (indented(lines, indent), None),
            (5, true, None) => (scalars(" "), None),
            (_, _, Some(_)) => (current.flat.clone(), Some(indented(1, indent))),
            _ => return None,
        };
        (flat != current.flat || broken != current.broken).then_some(Mutation {
            piece,
            flat,
            broken,
        })
    }

    fn apply(&mut self, mutation: &Mutation) -> Mutation {
        let piece = &mut self.pieces[mutation.piece];
        let previous = Mutation {
            piece: mutation.piece,
            flat: std::mem::replace(&mut piece.flat, mutation.flat.clone()),
            broken: std::mem::replace(&mut piece.broken, mutation.broken.clone()),
        };
        self.choices[mutation.piece] = std::iter::once(&mutation.flat)
            .chain(&mutation.broken)
            .map(|option| text(option))
            .collect();
        previous
    }

    /// The layout taking each break with probability `density` percent,
    /// decided per gap so that it is stable when other gaps change.
    fn layout(&self, seed: u64, density: u64) -> Result<String> {
        let mut result = Vec::new();
        for (index, piece) in self.pieces.iter().enumerate() {
            let mut random =
                Random((seed ^ (index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)) | 1);
            random.below(100);
            let gap = match &piece.broken {
                Some(broken) if (random.below(100) as u64) < density => broken,
                _ => &piece.flat,
            };
            result.extend_from_slice(gap);
            result.extend_from_slice(&piece.item);
        }
        scalar_string(result)
    }

    fn describe(&self, mutation: &Mutation, previous: &Mutation) -> String {
        let item = |index: usize| match self.original.items.get(index) {
            Some(item) => item.text.lines().next().unwrap_or_default().to_owned(),
            None => "<end of file>".to_owned(),
        };
        let options = |mutation: &Mutation| {
            let broken = mutation.broken.as_ref().map(|broken| text(broken));
            format!("{:?}/{broken:?}", text(&mutation.flat))
        };
        format!(
            "between `{}` and `{}` (gap {}): {} became {}",
            item(mutation.piece.wrapping_sub(1)),
            item(mutation.piece),
            mutation.piece,
            options(previous),
            options(mutation),
        )
    }
}

impl Formatter {
    /// Mutates the module's separators at random, `attempts` times, keeping
    /// what the layout rules allow, and asks Lean to read layouts of the
    /// result. See the module documentation. With `unchecked`, every mutation
    /// is kept: a control showing how often Lean objects without the rules.
    #[doc(hidden)]
    pub fn fuzz_layout_rules(
        &mut self,
        source: &str,
        seed: u64,
        attempts: usize,
        unchecked: bool,
    ) -> Result<FuzzReport> {
        let mut prepared = self.prepare(source)?;
        let clauses = prepared.rules()?;
        prepared.repair(&clauses);
        if !prepared.verified(&clauses) {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "module is not certified before mutation",
            ));
        }
        self.fuzz(prepared, &clauses, seed, attempts, unchecked)
    }

    /// The same, starting from the module as it is written instead of the
    /// formatter's layouts. This reaches the syntax the formatter does not
    /// lay out, for which rules are derived all the same. The input meets
    /// its own rules unless they ask for more than Lean does.
    #[doc(hidden)]
    pub fn fuzz_written_layout(
        &mut self,
        source: &str,
        seed: u64,
        attempts: usize,
    ) -> Result<FuzzReport> {
        let prepared = self.as_written(source)?;
        let clauses = prepared.rules()?;
        if !prepared.verified(&clauses) {
            let rule = prepared
                .report(&clauses)
                .into_iter()
                .find(|(proved, _)| !proved)
                .map(|(_, rule)| rule);
            let message = format!(
                "the input does not meet its own rules: {}",
                rule.unwrap_or_default()
            );
            return Err(Error::new(ErrorKind::Unsupported, message));
        }
        self.fuzz(prepared, &clauses, seed, attempts, false)
    }

    /// Lean is asked to read each layout against the module it read at the
    /// start, which is `prepared.original`.
    fn fuzz(
        &mut self,
        mut prepared: Prepared,
        clauses: &[crate::obligations::Clause],
        seed: u64,
        attempts: usize,
        unchecked: bool,
    ) -> Result<FuzzReport> {
        let mut report = FuzzReport::default();
        let mut random = Random(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) | 1);
        // Each kept mutation with the separator it replaced. A gap is mutated
        // at most once, so that mutations can be undone independently.
        let mut kept: Vec<(Mutation, Mutation)> = Vec::new();
        let mut touched = std::collections::HashSet::new();
        for _ in 0..attempts {
            let Some(mutation) = prepared.mutation(&mut random) else {
                continue;
            };
            if !touched.insert(mutation.piece) {
                continue;
            }
            let previous = prepared.apply(&mutation);
            if unchecked || prepared.verified(clauses) {
                kept.push((mutation, previous));
            } else {
                prepared.apply(&previous);
                touched.remove(&previous.piece);
                report.refused += 1;
            }
        }
        report.kept = kept.len();
        for density in [0, 100, 50, 15, 85] {
            report.layouts += 1;
            let layout = prepared.layout(seed, density)?;
            if self.reads_as(&prepared.original, &layout)? {
                continue;
            }
            if unchecked {
                // Without the rules there is nothing to trace the failure to.
                report.failures.push(format!("density {density}"));
                continue;
            }
            // Undo every mutation the failure does not need, keeping the
            // rules satisfied so that what remains is still their mistake.
            let mut needed = Vec::new();
            for (index, (mutation, previous)) in kept.iter().enumerate().rev() {
                prepared.apply(previous);
                let layout = prepared.layout(seed, density)?;
                if !prepared.verified(clauses) || self.reads_as(&prepared.original, &layout)? {
                    prepared.apply(mutation);
                    needed.push(index);
                }
            }
            let layout = prepared.layout(seed, density)?;
            let mut failure = format!("density {density}:");
            for &index in needed.iter().rev() {
                let (mutation, previous) = &kept[index];
                failure.push_str(&format!("\n    {}", prepared.describe(mutation, previous)));
            }
            failure.push_str(&format!("\n--- layout ---\n{layout}"));
            report.failures.push(failure);
            // Restore the full set for the next density.
            for (index, (mutation, _)) in kept.iter().enumerate() {
                if !needed.contains(&index) {
                    prepared.apply(mutation);
                }
            }
        }
        Ok(report)
    }
}

#[doc(hidden)]
#[derive(Debug, Default)]
pub struct NecessityReport {
    /// The kinds of rule marked necessary: where the rule comes from, and
    /// its guard.
    pub kinds: Vec<String>,
    /// The kinds of the rules that the layouts Lean was asked to read break.
    pub tried: Vec<String>,
    /// Layouts that break a necessary rule and that Lean was asked to read.
    pub layouts: usize,
    /// Layouts that break a necessary rule and that Lean read as the input
    /// all the same: the rule asks for more than Lean does.
    pub failures: Vec<String>,
}

/// The kind of a rule: where it comes from, without the tokens it names, and
/// its guards. `None` for a rule that every layout meets, because a guard of
/// it compares a position with none saved, or with itself.
fn kind(clause: &crate::obligations::Clause) -> Option<String> {
    let vacuous = |atom: &Atom| {
        atom.expect
            && match atom.guard {
                Guard::ColGt => atom.anchor.is_none(),
                Guard::ColGe | Guard::ColEq | Guard::LineEq => {
                    atom.anchor.is_none_or(|anchor| anchor == atom.token)
                }
                _ => false,
            }
    };
    if clause.atoms.iter().any(vacuous) {
        return None;
    }
    let origin = clause.origin.split('`').next().unwrap_or_default().trim();
    let guards: Vec<String> = clause
        .atoms
        .iter()
        .map(|atom| format!("{}{:?}", if atom.expect { "" } else { "not " }, atom.guard))
        .collect();
    Some(format!("{origin}: {}", guards.join(" or ")))
}

/// Separators before the item of a guard that may make it fail if it must
/// pass, or pass if it must fail. For a guard on the column, the first is
/// the column next to those that would not do. `column` is the one the guard
/// compares with, and `own` the item's.
fn breaking(atom: &Atom, column: Option<usize>, own: Option<usize>) -> Vec<Vec<u32>> {
    if atom.after_break {
        return Vec::new();
    }
    let at = |column: usize| indented(1, column);
    match (atom.guard, atom.expect, column) {
        (Guard::Ws, true, _) | (Guard::NoWs, false, _) => vec![Vec::new()],
        (Guard::NoWs | Guard::Linebreak, true, _) | (Guard::Ws, false, _) => vec![scalars(" ")],
        (Guard::Linebreak, false, _) => vec![at(own.unwrap_or(0))],
        (Guard::ColGt, true, Some(column)) => vec![at(column), at(0)],
        (Guard::ColGe, true, Some(column)) if column > 0 => vec![at(column - 1)],
        (Guard::ColEq, true, Some(column)) => vec![at(column + 1), at(column.saturating_sub(1))],
        (Guard::LineEq, true, Some(column)) => vec![at(column + 4)],
        (Guard::ColGt, false, Some(column)) => vec![at(column + 1)],
        (Guard::ColGe | Guard::ColEq, false, Some(column)) => vec![at(column)],
        (Guard::LineEq, false, _) => vec![scalars(" ")],
        _ => Vec::new(),
    }
}

impl Formatter {
    /// Tests the converse of the layout rules. A rule marked necessary claims
    /// that Lean reads no layout that breaks it as the input, and the cover
    /// check discards candidate layouts on that claim.
    ///
    /// With `candidates`, the layouts are the formatter's own candidates with
    /// one break taken and no other. Otherwise the module is taken as it is
    /// written, and for one necessary rule at a time the separator before
    /// an item it concerns is changed so as to break it. Lean must not read a layout
    /// that breaks a necessary rule as the input. At most `reads` layouts
    /// are tried, each for a rule not yet tried, and first those for a kind
    /// of rule not yet tried: as written, the kinds the module has fewest
    /// rules of come first. A kind that is not in `covered` is tried
    /// whatever `reads` is, so that over many modules every kind is.
    #[doc(hidden)]
    pub fn fuzz_necessary_rules(
        &mut self,
        source: &str,
        seed: u64,
        attempts: usize,
        reads: usize,
        candidates: bool,
        covered: &std::collections::HashSet<String>,
    ) -> Result<NecessityReport> {
        let mut prepared = if candidates {
            self.prepare(source)?
        } else {
            self.as_written(source)?
        };
        let clauses = prepared.rules()?;
        // The breaks the candidates may take. Each is tried alone.
        let mut breaks = Vec::new();
        for piece in 0..prepared.pieces.len() {
            if let Some(broken) = prepared.pieces[piece].broken.clone() {
                let flat = prepared.pieces[piece].flat.clone();
                prepared.apply(&Mutation {
                    piece,
                    flat,
                    broken: None,
                });
                breaks.push((piece, broken));
            }
        }
        let necessary: Vec<usize> = (0..clauses.len())
            .filter(|&index| clauses[index].necessary)
            .collect();
        let mut kinds: Vec<String> = necessary
            .iter()
            .filter_map(|&index| kind(&clauses[index]))
            .collect();
        kinds.sort_unstable();
        kinds.dedup();
        let mut report = NecessityReport {
            kinds,
            ..NecessityReport::default()
        };
        let violated = |prepared: &Prepared| -> Vec<usize> {
            let Some(limits) = crate::layout_core::bounds(&prepared.pieces) else {
                return Vec::new();
            };
            let breaks = |index: &usize| {
                crate::layout_core::refuted(&prepared.pieces, &limits, &clauses[*index].atoms)
            };
            necessary.iter().copied().filter(breaks).collect()
        };
        // The rules broken before any change are not tried. Lean read the
        // module as it is written, so it must break none.
        let mut seen = std::collections::HashSet::new();
        for index in violated(&prepared) {
            seen.insert(index);
            if !candidates {
                let rule = &prepared.report(&clauses)[index].1;
                report
                    .failures
                    .push(format!("the input as written\n    breaks: {rule}"));
            }
        }
        // The changes to try, each with the rules it breaks.
        let mut random = Random(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) | 1);
        let mut found: Vec<(Mutation, Vec<usize>)> = Vec::new();
        if candidates {
            // Each break that breaks a rule no earlier one breaks. Those
            // that break a kind of rule no earlier one breaks come first.
            let mut kinds = std::collections::HashSet::new();
            let mut rest = Vec::new();
            for _ in 0..attempts.min(breaks.len()) {
                let (piece, flat) = breaks.swap_remove(random.below(breaks.len()));
                let mutation = Mutation {
                    piece,
                    flat,
                    broken: None,
                };
                let previous = prepared.apply(&mutation);
                let broken = violated(&prepared);
                prepared.apply(&previous);
                let mut fresh = false;
                for &index in &broken {
                    fresh |= seen.insert(index);
                }
                if !fresh {
                    continue;
                }
                let mut first = false;
                for &index in &broken {
                    first |= kind(&clauses[index]).is_some_and(|kind| kinds.insert(kind));
                }
                if first {
                    found.push((mutation, broken));
                } else {
                    rest.push((mutation, broken));
                }
            }
            found.extend(rest);
            found.truncate(reads);
        } else {
            // The rules of each kind, the kinds with the fewest first.
            let limits = crate::layout_core::bounds(&prepared.pieces);
            let column = |item: usize| Some(limits.as_ref()?.get(item)?.low);
            let mut kinds: std::collections::BTreeMap<String, Vec<usize>> = Default::default();
            for &index in necessary.iter().filter(|index| !seen.contains(index)) {
                if let Some(kind) = kind(&clauses[index]) {
                    kinds.entry(kind).or_default().push(index);
                }
            }
            let mut kinds: Vec<_> = kinds
                .into_iter()
                .map(|(kind, rules)| (kind, rules.into_iter()))
                .collect();
            kinds.sort_by_key(|(_, rules)| rules.len());
            // The next rule of a kind that a change of the separator before
            // its item breaks, with that change.
            let mut tried = 0;
            let mut next = |rules: &mut std::vec::IntoIter<usize>, prepared: &mut Prepared| {
                for index in rules.by_ref() {
                    if tried == attempts {
                        return None;
                    }
                    tried += 1;
                    for atom in &clauses[index].atoms {
                        let Some(current) = prepared.pieces.get(atom.token) else {
                            continue;
                        };
                        let current = current.flat.clone();
                        let (column, own) = (atom.anchor.and_then(column), column(atom.token));
                        for flat in breaking(atom, column, own) {
                            if flat == current {
                                continue;
                            }
                            let mutation = Mutation {
                                piece: atom.token,
                                flat,
                                broken: None,
                            };
                            let previous = prepared.apply(&mutation);
                            let broken = violated(prepared);
                            prepared.apply(&previous);
                            if broken.contains(&index) {
                                return Some((mutation, broken));
                            }
                        }
                    }
                }
                None
            };
            // One rule of every kind not yet covered, then of each kind in
            // turn.
            for (kind, rules) in &mut kinds {
                if !covered.contains(kind) {
                    found.extend(next(rules, &mut prepared));
                }
            }
            let mut before = usize::MAX;
            while found.len() < reads && found.len() != before {
                before = found.len();
                for (_, rules) in &mut kinds {
                    if found.len() < reads {
                        found.extend(next(rules, &mut prepared));
                    }
                }
            }
        }
        for (mutation, broken) in found {
            let previous = prepared.apply(&mutation);
            report.layouts += 1;
            report
                .tried
                .extend(broken.iter().filter_map(|&index| kind(&clauses[index])));
            let layout = prepared.layout(seed, 0)?;
            if self.reads_as(&prepared.original, &layout)? {
                let rules = prepared.report(&clauses);
                let mut failure = prepared.describe(&mutation, &previous);
                for &index in &broken {
                    failure.push_str(&format!("\n    breaks: {}", rules[index].1));
                }
                report.failures.push(failure);
            }
            prepared.apply(&previous);
        }
        Ok(report)
    }
}
