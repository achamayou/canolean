// Explicit matches keep the verifier free of opaque Option::Try operations.
#![allow(clippy::question_mark, clippy::manual_map)]

use crate::canonical_core::{Piece, Score, append, max_size, score_less};

pub(crate) const COLUMNS: usize = 101;

pub(crate) struct Transition {
    pub(crate) column: usize,
    pub(crate) score: Score,
}

pub(crate) fn advance(text: &[u32], column: usize) -> Option<Transition> {
    if column >= COLUMNS {
        return None;
    }
    let mut result = Transition {
        column,
        score: Score {
            overflow: 0,
            linefeeds: 0,
        },
    };
    let mut i = 0;
    while i < text.len() {
        if text[i] == 10 {
            result.column = 0;
            result.score.linefeeds = match result.score.linefeeds.checked_add(1) {
                Some(next) => next,
                None => return None,
            };
        } else if result.column == 100 {
            result.score.overflow = match result.score.overflow.checked_add(1) {
                Some(next) => next,
                None => return None,
            };
        } else {
            result.column += 1;
        }
        i += 1;
    }
    Some(result)
}

pub(crate) fn add(left: Score, right: Score) -> Option<Score> {
    let overflow = match left.overflow.checked_add(right.overflow) {
        Some(value) => value,
        None => return None,
    };
    let linefeeds = match left.linefeeds.checked_add(right.linefeeds) {
        Some(value) => value,
        None => return None,
    };
    Some(Score {
        overflow,
        linefeeds,
    })
}

pub(crate) fn branch(piece: &Piece, broken: bool, column: usize, next: &[Score]) -> Option<Score> {
    let gap = if broken {
        match &piece.broken {
            Some(gap) => gap,
            None => return None,
        }
    } else {
        &piece.flat
    };
    let gap_state = match advance(gap, column) {
        Some(state) => state,
        None => return None,
    };
    let item_state = match advance(&piece.item, gap_state.column) {
        Some(state) => state,
        None => return None,
    };
    if item_state.column >= next.len() {
        return None;
    }
    let local = match add(gap_state.score, item_state.score) {
        Some(score) => score,
        None => return None,
    };
    add(local, next[item_state.column])
}

pub(crate) fn best_branch(piece: &Piece, column: usize, next: &[Score]) -> Option<(Score, bool)> {
    let flat = match branch(piece, false, column, next) {
        Some(score) => score,
        None => return None,
    };
    if piece.broken.is_some() {
        let broken = match branch(piece, true, column, next) {
            Some(score) => score,
            None => return None,
        };
        if score_less(broken, flat) {
            return Some((broken, true));
        }
    }
    Some((flat, false))
}

fn equal(left: Score, right: Score) -> bool {
    left.overflow == right.overflow && left.linefeeds == right.linefeeds
}

pub(crate) fn verify_row(piece: &Piece, current: &[Score], next: &[Score]) -> bool {
    if current.len() != COLUMNS || next.len() != COLUMNS {
        return false;
    }
    let mut column = 0;
    let mut valid = true;
    while column < COLUMNS && valid {
        match best_branch(piece, column, next) {
            Some((score, _)) => valid = equal(score, current[column]),
            None => valid = false,
        }
        column += 1;
    }
    valid
}

pub(crate) fn verify(pieces: &[Piece], rows: &[Vec<Score>]) -> bool {
    if rows.is_empty() || rows.len() - 1 != pieces.len() {
        return false;
    }
    let terminal = &rows[pieces.len()];
    if terminal.len() != COLUMNS {
        return false;
    }
    let zero = Score {
        overflow: 0,
        linefeeds: 0,
    };
    let mut column = 0;
    let mut valid = true;
    while column < COLUMNS && valid {
        valid = equal(terminal[column], zero);
        column += 1;
    }
    let mut i = 0;
    while i < pieces.len() && valid {
        valid = verify_row(&pieces[i], &rows[i], &rows[i + 1]);
        i += 1;
    }
    valid
}

fn emit_piece(piece: &Piece, broken: bool, column: usize) -> Option<(Vec<u32>, usize)> {
    let gap = if broken {
        match &piece.broken {
            Some(gap) => gap,
            None => return None,
        }
    } else {
        &piece.flat
    };
    let mut text = Vec::new();
    append(&mut text, gap);
    append(&mut text, &piece.item);
    match advance(&text, column) {
        Some(state) => Some((text, state.column)),
        None => None,
    }
}

pub(crate) fn emit(pieces: &[Piece], rows: &[Vec<Score>]) -> Option<(Vec<u32>, Vec<bool>)> {
    if max_size(pieces).is_none() {
        return None;
    }
    if !verify(pieces, rows) {
        return None;
    }
    let mut source = Vec::new();
    let mut breaks = Vec::new();
    let mut column = 0;
    let mut i = 0;
    let mut valid = true;
    while i < pieces.len() && valid {
        match best_branch(&pieces[i], column, &rows[i + 1]) {
            None => valid = false,
            Some((_, broken)) => match emit_piece(&pieces[i], broken, column) {
                Some((text, next_column)) => {
                    append(&mut source, &text);
                    column = next_column;
                    breaks.push(broken);
                }
                None => valid = false,
            },
        }
        i += 1;
    }
    if valid { Some((source, breaks)) } else { None }
}
