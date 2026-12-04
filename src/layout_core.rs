// Decides layout rules for every candidate layout at once.
// Explicit loops and matches keep this module extractable by the pinned Aeneas,
// which has no model of `Vec::is_empty`.
#![allow(
    clippy::question_mark,
    clippy::manual_map,
    clippy::needless_range_loop,
    clippy::len_zero
)]

use crate::canonical_core::{Piece, Score, score_less};
use crate::ranked_core::verify;

/// The whitespace checks of Lean's parser, plus an absolute column guard for
/// column-sensitive opaque extensions (such as Verso documentation comments).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Guard {
    Ws,
    NoWs,
    Linebreak,
    ColGt,
    ColGe,
    ColEq,
    LineEq,
    ColIs,
}

/// `guard`, evaluated before item `token`, must have the truth value `expect`
/// in every layout.
///
/// `Ws`, `NoWs` and `Linebreak` look at the text between item `anchor` and
/// item `token`. Without an anchor nothing precedes the token, and they fail.
/// The other guards compare where item `token` starts with where item
/// `anchor` starts. Without an anchor no position is saved, and they pass.
/// With `after_break` they speak only of the layouts whose separator before
/// the anchor has a line feed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Atom {
    pub(crate) guard: Guard,
    pub(crate) token: usize,
    pub(crate) anchor: Option<usize>,
    pub(crate) expect: bool,
    pub(crate) after_break: bool,
}

/// Scalars after the last line feed, if the text has one.
pub(crate) fn tail(text: &[u32]) -> Option<usize> {
    let mut result = None;
    let mut i = 0;
    while i < text.len() {
        if text[i] == 10 {
            result = Some(text.len() - i - 1);
        }
        i += 1;
    }
    result
}

/// The column after `text` when it starts at `column`.
fn after(text: &[u32], column: usize) -> Option<usize> {
    match tail(text) {
        Some(width) => Some(width),
        None => column.checked_add(text.len()),
    }
}

/// A range of columns.
#[derive(Clone, Copy)]
pub(crate) struct Columns {
    pub(crate) low: usize,
    pub(crate) high: usize,
}

/// The column after the separator's break option, or `otherwise` without one.
fn broken_after(piece: &Piece, column: usize, otherwise: usize) -> Option<usize> {
    match &piece.broken {
        Some(broken) => after(broken, column),
        None => Some(otherwise),
    }
}

/// The columns an item can start at, given those the previous item ends at.
fn start(piece: &Piece, end: Columns) -> Option<Columns> {
    let flat_low = match after(&piece.flat, end.low) {
        Some(column) => column,
        None => return None,
    };
    let flat_high = match after(&piece.flat, end.high) {
        Some(column) => column,
        None => return None,
    };
    let broken_low = match broken_after(piece, end.low, flat_low) {
        Some(column) => column,
        None => return None,
    };
    let broken_high = match broken_after(piece, end.high, flat_high) {
        Some(column) => column,
        None => return None,
    };
    let low = if broken_low < flat_low {
        broken_low
    } else {
        flat_low
    };
    let high = if broken_high > flat_high {
        broken_high
    } else {
        flat_high
    };
    Some(Columns { low, high })
}

/// The columns an item can end at, given those it can start at.
fn finish(piece: &Piece, start: Columns) -> Option<Columns> {
    let low = match after(&piece.item, start.low) {
        Some(column) => column,
        None => return None,
    };
    let high = match after(&piece.item, start.high) {
        Some(column) => column,
        None => return None,
    };
    Some(Columns { low, high })
}

/// The columns every item can start at, over all layouts.
pub(crate) fn bounds(pieces: &[Piece]) -> Option<Vec<Columns>> {
    let mut limits = Vec::new();
    let mut end = Columns { low: 0, high: 0 };
    let mut i = 0;
    while i < pieces.len() {
        let first = match start(&pieces[i], end) {
            Some(columns) => columns,
            None => return None,
        };
        limits.push(first);
        end = match finish(&pieces[i], first) {
            Some(columns) => columns,
            None => return None,
        };
        i += 1;
    }
    Some(limits)
}

fn breaks_always(piece: &Piece) -> bool {
    if tail(&piece.flat).is_none() {
        return false;
    }
    match &piece.broken {
        Some(broken) => tail(broken).is_some(),
        None => true,
    }
}

fn breaks_never(piece: &Piece) -> bool {
    if tail(&piece.flat).is_some() {
        return false;
    }
    match &piece.broken {
        Some(broken) => tail(broken).is_none(),
        None => true,
    }
}

fn empty_always(piece: &Piece) -> bool {
    if piece.flat.len() != 0 {
        return false;
    }
    match &piece.broken {
        Some(broken) => broken.len() == 0,
        None => true,
    }
}

fn empty_never(piece: &Piece) -> bool {
    if piece.flat.len() == 0 {
        return false;
    }
    match &piece.broken {
        Some(broken) => broken.len() != 0,
        None => true,
    }
}

/// Whether the separator before item `i` has a line feed in every layout, or
/// the item has one and comes before item `to`.
fn feeds_always(pieces: &[Piece], i: usize, to: usize) -> bool {
    if breaks_always(&pieces[i]) {
        return true;
    }
    i < to && tail(&pieces[i].item).is_some()
}

/// Whether the separator before item `i` has a line feed in no layout, and
/// the item has none or does not come before item `to`.
fn feeds_never(pieces: &[Piece], i: usize, to: usize) -> bool {
    if !breaks_never(&pieces[i]) {
        return false;
    }
    i >= to || tail(&pieces[i].item).is_none()
}

/// Whether the text between the items `from` and `to` has a line feed in
/// every layout. Requires `from < to < pieces.len()`.
fn feeds_somewhere(pieces: &[Piece], from: usize, to: usize) -> bool {
    let mut found = false;
    let mut i = from + 1;
    while i <= to && !found {
        found = feeds_always(pieces, i, to);
        i += 1;
    }
    found
}

/// Whether the text between the items `from` and `to` has a line feed in no
/// layout. Requires `from < to < pieces.len()`.
fn feeds_nowhere(pieces: &[Piece], from: usize, to: usize) -> bool {
    let mut none = true;
    let mut i = from + 1;
    while i <= to && none {
        none = feeds_never(pieces, i, to);
        i += 1;
    }
    none
}

/// Whether the text between the items `from` and `to` is empty in no layout.
/// Requires `from < to < pieces.len()`.
fn separated(pieces: &[Piece], from: usize, to: usize) -> bool {
    // An item in between with any text keeps the gap from being empty.
    if to - from > 1 && pieces[from + 1].item.len() != 0 {
        return true;
    }
    empty_never(&pieces[to])
}

/// Whether the text between the items `from` and `to` is empty in every
/// layout. Requires `from < to < pieces.len()`.
fn joined(pieces: &[Piece], from: usize, to: usize) -> bool {
    to - from == 1 && empty_always(&pieces[to])
}

/// Whether the text between the items `from` and `to` makes the guard have
/// the value `expect` in every layout.
fn gap(pieces: &[Piece], from: usize, to: usize, guard: Guard, expect: bool) -> bool {
    if to <= from || to >= pieces.len() {
        return false;
    }
    match guard {
        Guard::Ws => {
            if expect {
                separated(pieces, from, to)
            } else {
                joined(pieces, from, to)
            }
        }
        Guard::NoWs => {
            if expect {
                joined(pieces, from, to)
            } else {
                separated(pieces, from, to)
            }
        }
        Guard::Linebreak => {
            if expect {
                feeds_somewhere(pieces, from, to)
            } else {
                feeds_nowhere(pieces, from, to)
            }
        }
        Guard::ColGt | Guard::ColGe | Guard::ColEq | Guard::LineEq | Guard::ColIs => false,
    }
}

/// Whether the guard has the value `expect` when the token is at `column` on
/// a later line than the anchor, whose column is within `low..=high`.
fn related(guard: Guard, expect: bool, column: usize, low: usize, high: usize) -> bool {
    match guard {
        Guard::ColGt => {
            if expect {
                column > high
            } else {
                column <= low
            }
        }
        Guard::ColGe => {
            if expect {
                column >= high
            } else {
                column < low
            }
        }
        Guard::ColEq => {
            if expect {
                column == low && low == high
            } else {
                column < low || column > high
            }
        }
        Guard::LineEq => !expect,
        Guard::Ws | Guard::NoWs | Guard::Linebreak | Guard::ColIs => false,
    }
}

/// Whether the guard has the value `expect` when the token is `width`
/// scalars to the right of the anchor on the anchor's line.
fn inline(guard: Guard, expect: bool, width: usize) -> bool {
    match guard {
        Guard::ColGt => {
            if width != 0 {
                expect
            } else {
                !expect
            }
        }
        Guard::ColGe | Guard::LineEq => expect,
        Guard::ColEq => {
            if width == 0 {
                expect
            } else {
                !expect
            }
        }
        Guard::Ws | Guard::NoWs | Guard::Linebreak | Guard::ColIs => false,
    }
}

fn broken_tail(piece: &Piece) -> Option<usize> {
    match &piece.broken {
        Some(broken) => tail(broken),
        None => None,
    }
}

/// Whether the break option also stays on the line with this width.
fn same_width(broken: &[u32], width: usize) -> bool {
    tail(broken).is_some() || broken.len() == width
}

/// The width of the separator when it stays on the line, if it has one width.
fn inline_width(piece: &Piece) -> Option<usize> {
    if tail(&piece.flat).is_some() {
        return None;
    }
    let single = match &piece.broken {
        None => true,
        Some(broken) => same_width(broken, piece.flat.len()),
    };
    if single { Some(piece.flat.len()) } else { None }
}

/// Whether a line that starts with `indent` scalars, when there is one, puts
/// the token `width` scalars further on where the guard wants it.
fn placed(
    indent: Option<usize>,
    width: usize,
    guard: Guard,
    expect: bool,
    columns: Columns,
) -> bool {
    match indent {
        None => true,
        Some(indent) => match indent.checked_add(width) {
            Some(column) => related(guard, expect, column, columns.low, columns.high),
            None => false,
        },
    }
}

/// What one more piece to the left decides: whether the guard still has its
/// value, whether the token can still be on the anchor's line, and how far
/// the token is from the start of the scanned text.
struct Step {
    valid: bool,
    scanning: bool,
    width: usize,
}

/// Looks at the separator before item `index` and at the item before it,
/// when the token is `width` scalars to the right of item `index` on its line.
fn step(
    pieces: &[Piece],
    index: usize,
    width: usize,
    guard: Guard,
    expect: bool,
    columns: Columns,
) -> Step {
    let failed = Step {
        valid: false,
        scanning: false,
        width,
    };
    if index >= pieces.len() || index == 0 {
        return failed;
    }
    let piece = &pieces[index];
    if !placed(tail(&piece.flat), width, guard, expect, columns) {
        return failed;
    }
    if !placed(broken_tail(piece), width, guard, expect, columns) {
        return failed;
    }
    if breaks_always(piece) {
        return Step {
            valid: true,
            scanning: false,
            width,
        };
    }
    let extra = match inline_width(piece) {
        Some(extra) => extra,
        None => return failed,
    };
    let width = match width.checked_add(extra) {
        Some(width) => width,
        None => return failed,
    };
    let item = &pieces[index - 1].item;
    match tail(item) {
        // The item ends the line, so the token's line starts inside it.
        Some(indent) => Step {
            valid: placed(Some(indent), width, guard, expect, columns),
            scanning: false,
            width,
        },
        None => match width.checked_add(item.len()) {
            Some(width) => Step {
                valid: true,
                scanning: true,
                width,
            },
            None => failed,
        },
    }
}

/// Whether the relation between the start of item `to` and the start of the
/// earlier item `from` has the truth value `expect` in every layout in which
/// `from` starts within `columns`.
///
/// Every place the line of `to` can start is tried: a separator option with a
/// line feed, or an item with one. Each fixes the column of `to`, which is
/// compared with the extreme columns of `from`. Layouts with no line feed in
/// between put `to` on the line of `from`, as far to the right as the text
/// between them is wide.
fn position(
    pieces: &[Piece],
    columns: Columns,
    from: usize,
    to: usize,
    guard: Guard,
    expect: bool,
) -> bool {
    if to >= pieces.len() || from > to {
        return false;
    }
    let mut width = 0usize;
    let mut index = to;
    let mut scanning = true;
    let mut valid = true;
    while index > from && scanning && valid {
        let next = step(pieces, index, width, guard, expect, columns);
        valid = next.valid;
        scanning = next.scanning;
        width = next.width;
        index -= 1;
    }
    if !valid {
        return false;
    }
    if scanning {
        inline(guard, expect, width)
    } else {
        true
    }
}

/// The columns the anchor of an `after_break` atom starts at in the layouts
/// the atom speaks of, which put a line feed in the separator before it.
/// `None` when there are no such layouts.
fn broken_anchor(piece: &Piece) -> Option<Columns> {
    match tail(&piece.flat) {
        None => match broken_tail(piece) {
            None => None,
            Some(indent) => Some(Columns {
                low: indent,
                high: indent,
            }),
        },
        Some(first) => match broken_tail(piece) {
            None => Some(Columns {
                low: first,
                high: first,
            }),
            Some(second) => {
                if first < second {
                    Some(Columns {
                        low: first,
                        high: second,
                    })
                } else {
                    Some(Columns {
                        low: second,
                        high: first,
                    })
                }
            }
        },
    }
}

/// Whether the positional guard of the atom, with its anchor at item `from`,
/// has its expected truth value in every layout the atom speaks of.
fn anchored(pieces: &[Piece], limits: &[Columns], atom: &Atom, from: usize) -> bool {
    if from >= limits.len() || from >= pieces.len() {
        return false;
    }
    if atom.after_break {
        match broken_anchor(&pieces[from]) {
            // No layout has the line feed, so nothing is required.
            None => true,
            Some(columns) => position(pieces, columns, from, atom.token, atom.guard, atom.expect),
        }
    } else {
        position(
            pieces,
            limits[from],
            from,
            atom.token,
            atom.guard,
            atom.expect,
        )
    }
}

/// Whether the atom has its expected truth value in every layout it speaks
/// of. `limits` must come from `bounds`.
pub(crate) fn holds(pieces: &[Piece], limits: &[Columns], atom: &Atom) -> bool {
    match atom.guard {
        Guard::Ws | Guard::NoWs | Guard::Linebreak => match atom.anchor {
            // Nothing precedes the first token, so these guards all fail.
            None => !atom.expect,
            Some(from) => gap(pieces, from, atom.token, atom.guard, atom.expect),
        },
        Guard::ColGt | Guard::ColGe | Guard::ColEq | Guard::LineEq => match atom.anchor {
            // Without a saved position the guard passes.
            None => atom.expect,
            Some(from) => anchored(pieces, limits, atom, from),
        },
        Guard::ColIs => match atom.anchor {
            None => !atom.expect,
            Some(column) => {
                if atom.after_break || atom.token >= limits.len() {
                    false
                } else {
                    let col = limits[atom.token];
                    if atom.expect {
                        col.low == column && col.high == column
                    } else {
                        col.high < column || col.low > column
                    }
                }
            }
        },
    }
}

/// Whether one of the atoms is proved for every layout.
fn proved(pieces: &[Piece], limits: &[Columns], atoms: &[Atom]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < atoms.len() && !found {
        found = holds(pieces, limits, &atoms[i]);
        i += 1;
    }
    found
}

/// Whether every candidate layout satisfies every clause. A clause is
/// satisfied when one of its atoms holds.
pub(crate) fn verified(pieces: &[Piece], clauses: &[Vec<Atom>]) -> bool {
    let limits = match bounds(pieces) {
        Some(limits) => limits,
        None => return false,
    };
    let mut valid = true;
    let mut i = 0;
    while i < clauses.len() && valid {
        valid = proved(pieces, &limits, &clauses[i]);
        i += 1;
    }
    valid
}

fn eq_scalars(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while i < a.len() && same {
        same = a[i] == b[i];
        i += 1;
    }
    same
}

fn copy_scalars(xs: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        out.push(xs[i]);
        i += 1;
    }
    out
}

pub(crate) fn copy_piece(piece: &Piece) -> Piece {
    let broken = match &piece.broken {
        Some(b) => Some(copy_scalars(b)),
        None => None,
    };
    Piece {
        flat: copy_scalars(&piece.flat),
        broken,
        item: copy_scalars(&piece.item),
    }
}

/// How `rep` relates to `orig`:
/// 0 = invalid, 1 = unchanged, 2 = dropped `broken`, 3 = dropped `flat`.
pub(crate) fn refines_piece(orig: &Piece, rep: &Piece) -> u8 {
    if !eq_scalars(&orig.item, &rep.item) {
        return 0;
    }
    match (&orig.broken, &rep.broken) {
        (None, None) => {
            if eq_scalars(&orig.flat, &rep.flat) {
                1
            } else {
                0
            }
        }
        (Some(ob), Some(rb)) => {
            if eq_scalars(&orig.flat, &rep.flat) && eq_scalars(ob, rb) {
                1
            } else {
                0
            }
        }
        (Some(ob), None) => {
            if eq_scalars(&orig.flat, &rep.flat) {
                2
            } else if eq_scalars(ob, &rep.flat) {
                3
            } else {
                0
            }
        }
        (None, Some(_)) => 0,
    }
}

fn eq_pieces(a: &[Piece], b: &[Piece]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while i < a.len() && same {
        same = refines_piece(&a[i], &b[i]) == 1;
        i += 1;
    }
    same
}

fn refines_all(original: &[Piece], repaired: &[Piece]) -> bool {
    if original.len() != repaired.len() {
        return false;
    }
    let mut ok = true;
    let mut i = 0;
    while i < original.len() && ok {
        ok = refines_piece(&original[i], &repaired[i]) != 0;
        i += 1;
    }
    ok
}

pub(crate) fn fix_piece(pieces: &[Piece], k: usize, use_broken: bool) -> Vec<Piece> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < pieces.len() {
        if i == k {
            let gap = if use_broken {
                match &pieces[i].broken {
                    Some(b) => copy_scalars(b),
                    None => copy_scalars(&pieces[i].flat),
                }
            } else {
                copy_scalars(&pieces[i].flat)
            };
            out.push(Piece {
                flat: gap,
                broken: None,
                item: copy_scalars(&pieces[i].item),
            });
        } else {
            out.push(copy_piece(&pieces[i]));
        }
        i += 1;
    }
    out
}

/// Whether `atom` is falsified in every candidate layout of `pieces`:
/// its precondition (`concerns`) holds and its guard evaluates to `!atom.expect`.
#[allow(clippy::single_match, clippy::collapsible_match)]
fn falsified(pieces: &[Piece], limits: &[Columns], atom: &Atom) -> bool {
    if atom.after_break {
        match atom.anchor {
            Some(from) => {
                if from >= pieces.len() || !breaks_always(&pieces[from]) {
                    return false;
                }
            }
            None => {}
        }
    }
    let negated = Atom {
        guard: atom.guard,
        token: atom.token,
        anchor: atom.anchor,
        expect: !atom.expect,
        after_break: atom.after_break,
    };
    holds(pieces, limits, &negated)
}

/// Whether every atom in `atoms` is falsified in every candidate layout of
/// `pieces`.
pub(crate) fn refuted(pieces: &[Piece], limits: &[Columns], atoms: &[Atom]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < atoms.len() && all {
        all = falsified(pieces, limits, &atoms[i]);
        i += 1;
    }
    all
}

/// Whether every candidate layout of `pieces` has a strictly larger `breakCode`
/// than a layout whose line-feed bits are `winner_lf`.
pub(crate) fn breaks_strictly_worse(winner_lf: &[bool], pieces: &[Piece]) -> bool {
    if winner_lf.len() != pieces.len() {
        return false;
    }
    let mut prefix_ok = true;
    let mut found = false;
    let mut i = 0;
    while i < pieces.len() && prefix_ok && !found {
        let always = breaks_always(&pieces[i]);
        if winner_lf[i] {
            if !always {
                prefix_ok = false;
            }
        } else if always {
            found = true;
        }
        i += 1;
    }
    found
}

pub(crate) fn winner_linefeeds(repaired: &[Piece], winner_bits: &[bool]) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < repaired.len() && i < winner_bits.len() {
        let has_lf = if winner_bits[i] {
            broken_tail(&repaired[i]).is_some()
        } else {
            tail(&repaired[i].flat).is_some()
        };
        out.push(has_lf);
        i += 1;
    }
    out
}

/// One step in a verified cover tree partitioning all candidate layouts of
/// `original`:
/// - `tag == 0` (Kept): this sub-box equals `repaired`.
/// - `tag == 1` (Refuted): every layout violates `necessary[arg0]`.
/// - `tag == 2` (Dominated): `ranked_core::verify(box, tables[arg0])` holds
///   and every layout in this sub-box is strictly outranked by the emitted
///   winner.
/// - `tag == 3` (Split): flexible boundary `arg0` splits into `steps[arg1]`
///   (flat) and `steps[arg2]` (broken), with `arg1 > index` and `arg2 > index`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CoverStep {
    pub(crate) tag: u8,
    pub(crate) arg0: usize,
    pub(crate) arg1: usize,
    pub(crate) arg2: usize,
}

#[allow(clippy::too_many_arguments)]
fn check_cover_step(
    pieces: &[Piece],
    repaired: &[Piece],
    winner_score: Score,
    winner_lf: &[bool],
    necessary: &[Vec<Atom>],
    tables: &[Vec<Vec<Score>>],
    steps: &[CoverStep],
    index: usize,
) -> bool {
    if index >= steps.len() {
        return false;
    }
    let step = steps[index];
    if step.tag == 0 {
        eq_pieces(pieces, repaired)
    } else if step.tag == 1 {
        if step.arg0 >= necessary.len() {
            return false;
        }
        match bounds(pieces) {
            None => false,
            Some(limits) => refuted(pieces, &limits, &necessary[step.arg0]),
        }
    } else if step.tag == 2 {
        if step.arg0 >= tables.len() {
            return false;
        }
        let rows = &tables[step.arg0];
        if rows.len() == 0 || rows[0].len() == 0 {
            return false;
        }
        if !verify(pieces, rows) {
            return false;
        }
        let bound = rows[0][0];
        if score_less(winner_score, bound) {
            true
        } else if winner_score.overflow == bound.overflow
            && winner_score.linefeeds == bound.linefeeds
        {
            breaks_strictly_worse(winner_lf, pieces)
        } else {
            false
        }
    } else if step.tag == 3 {
        let k = step.arg0;
        if k >= pieces.len() || pieces[k].broken.is_none() {
            return false;
        }
        if step.arg1 <= index || step.arg2 <= index {
            return false;
        }
        let flat_box = fix_piece(pieces, k, false);
        if !check_cover_step(
            &flat_box,
            repaired,
            winner_score,
            winner_lf,
            necessary,
            tables,
            steps,
            step.arg1,
        ) {
            return false;
        }
        let broken_box = fix_piece(pieces, k, true);
        check_cover_step(
            &broken_box,
            repaired,
            winner_score,
            winner_lf,
            necessary,
            tables,
            steps,
            step.arg2,
        )
    } else {
        false
    }
}

/// Verifies that `repaired` refines `original` and that the cover tree in
/// `steps` accounts for every candidate layout of `original` as either inside
/// `repaired`, refuted by a necessary clause, or strictly outranked by the
/// emitted winner `(winner_rows[0][0], winner_bits)`.
pub(crate) fn cover_verified(
    original: &[Piece],
    repaired: &[Piece],
    winner_rows: &[Vec<Score>],
    winner_bits: &[bool],
    necessary: &[Vec<Atom>],
    tables: &[Vec<Vec<Score>>],
    steps: &[CoverStep],
) -> bool {
    if !refines_all(original, repaired) {
        return false;
    }
    if winner_bits.len() != repaired.len() || winner_rows.len() == 0 || winner_rows[0].len() == 0 {
        return false;
    }
    let winner_lf = winner_linefeeds(repaired, winner_bits);
    check_cover_step(
        original,
        repaired,
        winner_rows[0][0],
        &winner_lf,
        necessary,
        tables,
        steps,
        0,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical_core::{layout_count, render};

    fn scalars(text: &str) -> Vec<u32> {
        text.chars().map(u32::from).collect()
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

    /// Where the separator and the item of every piece start in the layout
    /// with this index.
    fn starts(pieces: &[Piece], index: usize) -> Vec<(usize, usize)> {
        let mut stride = layout_count(pieces, usize::MAX).unwrap();
        let mut remaining = index;
        let mut offset = 0;
        let mut result = Vec::new();
        for piece in pieces {
            let mut gap = &piece.flat;
            if let Some(broken) = &piece.broken {
                stride /= 2;
                if remaining >= stride {
                    remaining -= stride;
                    gap = broken;
                }
            }
            result.push((offset, offset + gap.len()));
            offset += gap.len() + piece.item.len();
        }
        result
    }

    fn positional(guard: Guard) -> bool {
        matches!(
            guard,
            Guard::ColGt | Guard::ColGe | Guard::ColEq | Guard::LineEq
        )
    }

    /// The guard as Lean evaluates it on rendered text.
    fn evaluate(text: &[u32], starts: &[(usize, usize)], pieces: &[Piece], atom: &Atom) -> bool {
        let place = |offset: usize| {
            let line = text[..offset].iter().filter(|&&c| c == 10).count();
            let column = text[..offset]
                .iter()
                .rev()
                .take_while(|&&c| c != 10)
                .count();
            (line, column)
        };
        let to = starts[atom.token].1;
        let Some(anchor) = atom.anchor else {
            return positional(atom.guard);
        };
        if atom.guard == Guard::ColIs {
            let (_, column) = place(to);
            return column == anchor;
        }
        if positional(atom.guard) {
            let (line, column) = place(to);
            let (saved_line, saved_column) = place(starts[anchor].1);
            return match atom.guard {
                Guard::ColGt => column > saved_column,
                Guard::ColGe => column >= saved_column,
                Guard::ColEq => column == saved_column,
                _ => line == saved_line,
            };
        }
        let gap = &text[starts[anchor].1 + pieces[anchor].item.len()..to];
        match atom.guard {
            Guard::Ws => !gap.is_empty(),
            Guard::NoWs => gap.is_empty(),
            _ => gap.contains(&10),
        }
    }

    #[test]
    fn a_proved_atom_holds_in_every_layout_it_speaks_of() {
        let separators = ["", " ", "\n", "\n  ", "\n    ", "\n\n", "  "];
        let items = ["a", "bb", "ccc", "d\ne", "ffff\n g", ""];
        let guards = [
            Guard::Ws,
            Guard::NoWs,
            Guard::Linebreak,
            Guard::ColGt,
            Guard::ColGe,
            Guard::ColEq,
            Guard::LineEq,
            Guard::ColIs,
        ];
        let mut random = Random(0x9e37_79b9_7f4a_7c15);
        let mut proved = 0;
        let mut universal = 0;
        for _ in 0..6000 {
            let length = 2 + random.below(6);
            let mut pieces = Vec::new();
            for _ in 0..length {
                let flexible = random.below(3) == 0;
                let flat = if flexible {
                    " "
                } else {
                    separators[random.below(separators.len())]
                };
                // A break option usually has a line feed, but the rules must not rely on it.
                let broken = flexible.then(|| scalars(separators[1 + random.below(6)]));
                let item = items[random.below(items.len())];
                pieces.push(Piece {
                    flat: scalars(flat),
                    broken,
                    item: scalars(item),
                });
            }
            let limits = bounds(&pieces).unwrap();
            let count = layout_count(&pieces, usize::MAX).unwrap();
            let layouts: Vec<_> = (0..count)
                .map(|index| (render(&pieces, index).unwrap(), starts(&pieces, index)))
                .collect();
            for _ in 0..40 {
                let guard = guards[random.below(guards.len())];
                let token = random.below(length);
                let anchor = if random.below(5) == 0 {
                    None
                } else if guard == Guard::ColIs {
                    Some(random.below(10))
                } else if positional(guard) {
                    Some(random.below(token + 1))
                } else if token == 0 {
                    None
                } else {
                    Some(random.below(token))
                };
                let after_break = if guard == Guard::ColIs {
                    false
                } else {
                    random.below(3) == 0
                };
                let atom = Atom {
                    guard,
                    token,
                    anchor,
                    expect: random.below(2) == 0,
                    after_break,
                };
                // An `after_break` atom speaks only of layouts with a line feed just before its anchor.
                let concerned = |text: &[u32], starts: &[(usize, usize)]| match atom.anchor {
                    Some(anchor) if atom.after_break && positional(guard) => {
                        text[starts[anchor].0..starts[anchor].1].contains(&10)
                    }
                    _ => true,
                };
                let always = layouts.iter().all(|(text, starts)| {
                    !concerned(text, starts)
                        || evaluate(text, starts, &pieces, &atom) == atom.expect
                });
                universal += usize::from(always);
                if holds(&pieces, &limits, &atom) {
                    proved += 1;
                    assert!(always, "{atom:?} over {:?}", layouts[0].0);
                }
            }
            // A clause is proved exactly when one of its atoms is.
            let atom = |token| Atom {
                guard: Guard::Ws,
                token,
                anchor: Some(0),
                expect: true,
                after_break: false,
            };
            let clauses = vec![vec![atom(1)], vec![atom(length - 1), atom(1)]];
            assert_eq!(
                verified(&pieces, &clauses),
                holds(&pieces, &limits, &atom(1))
            );
            assert!(!verified(&pieces, &[Vec::new()]));
        }
        // The decision is sound by the assertion above; it should also rarely give up.
        assert!(
            proved * 10 >= universal * 9,
            "proved {proved} of {universal}"
        );
    }

    #[test]
    fn wrapped_arguments_need_an_anchor_at_a_known_column() {
        let piece = |flat: &str, broken: Option<&str>, item: &str| Piece {
            flat: scalars(flat),
            broken: broken.map(scalars),
            item: scalars(item),
        };
        let argument = |anchor| Atom {
            guard: Guard::ColGt,
            token: 3,
            anchor: Some(anchor),
            expect: true,
            after_break: false,
        };
        // `def f := let x := g a`, with a break allowed before `let` and before `a`.
        let inline = [
            piece("", None, "def f :="),
            piece(" ", Some("\n  "), "let x :="),
            piece(" ", None, "g"),
            piece(" ", Some("\n    "), "a"),
            piece("\n", None, ""),
        ];
        let limits = bounds(&inline).unwrap();
        // Against the command the argument is always indented; against an inline `let` it is not.
        assert!(holds(&inline, &limits, &argument(0)));
        assert!(!holds(&inline, &limits, &argument(1)));
        let block = [
            piece("", None, "def f :="),
            piece("\n  ", None, "let x :="),
            piece(" ", None, "g"),
            piece(" ", Some("\n    "), "a"),
            piece("\n", None, ""),
        ];
        let limits = bounds(&block).unwrap();
        assert!(holds(&block, &limits, &argument(1)));
    }

    #[test]
    fn cover_verified_certifies_splits_refutations_and_dominance_and_rejects_invalid_covers() {
        let piece = |flat: &str, broken: Option<&str>, item: &str| Piece {
            flat: scalars(flat),
            broken: broken.map(scalars),
            item: scalars(item),
        };
        let long_arg = "x".repeat(95);
        // `def f :=` (0), `let x :=` (1, flexible), `g` (2), `xxxx...` (3, flexible), EOF (4).
        // Necessary rule: `ColGt(1, 3)` — argument `xxxx...` must stay right of `let`.
        let original = [
            piece("", None, "def f :="),
            piece(" ", Some("\n  "), "let x :="),
            piece(" ", None, "g"),
            piece(" ", Some("\n    "), &long_arg),
            piece("\n", None, ""),
        ];
        // Promoted `let` to broken: `let` at col 2, `xxxx...` can wrap to col 4 (> 2).
        let repaired = fix_piece(&original, 1, true);
        let winner_rows = crate::ranked::plan(&repaired).unwrap();
        let (_, winner_bits) = crate::ranked_core::emit(&repaired, &winner_rows).unwrap();

        let col_gt = Atom {
            guard: Guard::ColGt,
            token: 3,
            anchor: Some(1),
            expect: true,
            after_break: false,
        };
        let necessary = vec![vec![col_gt]];

        // When `let` stays flat (col 9) and `xxxx...` stays flat, it overflows > 100 (dominated).
        // When `let` stays flat (col 9) and `xxxx...` wraps (col 4 <= 9), ColGt is refuted.
        let flat_let = fix_piece(&original, 1, false);
        let flat_both = fix_piece(&flat_let, 3, false);
        let dom_rows = crate::ranked::plan(&flat_both).unwrap();
        let tables = vec![dom_rows];
        let steps = [
            // 0: split on `let` (1): flat -> 1, broken -> 4 (Kept)
            CoverStep {
                tag: 3,
                arg0: 1,
                arg1: 1,
                arg2: 4,
            },
            // 1: split on `xxxx...` (3): flat -> 2 (Dominated), broken -> 3 (Refuted)
            CoverStep {
                tag: 3,
                arg0: 3,
                arg1: 2,
                arg2: 3,
            },
            CoverStep {
                tag: 2,
                arg0: 0,
                arg1: 0,
                arg2: 0,
            },
            CoverStep {
                tag: 1,
                arg0: 0,
                arg1: 0,
                arg2: 0,
            },
            CoverStep {
                tag: 0,
                arg0: 0,
                arg1: 0,
                arg2: 0,
            },
        ];
        assert!(cover_verified(
            &original,
            &repaired,
            &winner_rows,
            &winner_bits,
            &necessary,
            &tables,
            &steps,
        ));

        // Claiming `flat_let` is refuted directly (without splitting `3`) must fail,
        // because `(let=flat, xxxx=flat)` satisfies `ColGt(1, 3)`.
        let bad_steps = [
            CoverStep {
                tag: 3,
                arg0: 1,
                arg1: 1,
                arg2: 2,
            },
            CoverStep {
                tag: 1,
                arg0: 0,
                arg1: 0,
                arg2: 0,
            },
            CoverStep {
                tag: 0,
                arg0: 0,
                arg1: 0,
                arg2: 0,
            },
        ];
        assert!(!cover_verified(
            &original,
            &repaired,
            &winner_rows,
            &winner_bits,
            &necessary,
            &tables,
            &bad_steps,
        ));
    }
}
