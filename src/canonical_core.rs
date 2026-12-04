// Explicit matches avoid opaque Option::Try operations in the pinned Aeneas backend.
#![allow(clippy::question_mark)]

pub(crate) struct Piece {
    pub(crate) flat: Vec<u32>,
    pub(crate) broken: Option<Vec<u32>>,
    pub(crate) item: Vec<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Score {
    pub(crate) overflow: usize,
    pub(crate) linefeeds: usize,
}

#[cfg(test)]
#[derive(Clone, Copy)]
pub(crate) struct Winner {
    pub(crate) index: usize,
    pub(crate) score: Score,
}

fn piece_size(piece: &Piece) -> Option<usize> {
    let mut width = piece.flat.len();
    if let Some(broken) = &piece.broken
        && broken.len() > width
    {
        width = broken.len();
    }
    width.checked_add(piece.item.len())
}

pub(crate) fn max_size(pieces: &[Piece]) -> Option<usize> {
    let mut size = 0usize;
    let mut i = 0;
    while i < pieces.len() {
        let width = match piece_size(&pieces[i]) {
            Some(width) => width,
            None => return None,
        };
        size = match size.checked_add(width) {
            Some(next) => next,
            None => return None,
        };
        i += 1;
    }
    Some(size)
}

#[cfg(test)]
pub(crate) fn layout_count(pieces: &[Piece], limit: usize) -> Option<usize> {
    let mut count = 1usize;
    let mut i = 0;
    while i < pieces.len() {
        if pieces[i].broken.is_some() {
            count = match count.checked_mul(2) {
                Some(next) => next,
                None => return None,
            };
        }
        if count > limit {
            return None;
        }
        i += 1;
    }
    if count > limit { None } else { Some(count) }
}

pub(crate) fn append(source: &mut Vec<u32>, text: &[u32]) {
    let mut i = 0;
    while i < text.len() {
        source.push(text[i]);
        i += 1;
    }
}

#[cfg(test)]
pub(crate) fn render(pieces: &[Piece], index: usize) -> Option<Vec<u32>> {
    let count = match layout_count(pieces, usize::MAX) {
        Some(count) => count,
        None => return None,
    };
    if index >= count {
        return None;
    }
    let mut stride = count;
    let mut remaining = index;
    let mut source = Vec::new();
    let mut i = 0;
    while i < pieces.len() {
        let piece = &pieces[i];
        let mut gap = &piece.flat;
        if let Some(broken) = &piece.broken {
            stride /= 2;
            if remaining >= stride {
                remaining -= stride;
                gap = broken;
            }
        }
        append(&mut source, gap);
        append(&mut source, &piece.item);
        i += 1;
    }
    Some(source)
}

#[cfg(test)]
pub(crate) fn measure(source: &[u32]) -> Option<Score> {
    let mut overflow = 0usize;
    let mut linefeeds = 0usize;
    let mut column = 0usize;
    let mut i = 0;
    while i < source.len() {
        if source[i] == 10 {
            linefeeds = match linefeeds.checked_add(1) {
                Some(next) => next,
                None => return None,
            };
            column = 0;
        } else {
            column = match column.checked_add(1) {
                Some(next) => next,
                None => return None,
            };
            if column > 100 {
                overflow = match overflow.checked_add(1) {
                    Some(next) => next,
                    None => return None,
                };
            }
        }
        i += 1;
    }
    Some(Score {
        overflow,
        linefeeds,
    })
}

pub(crate) fn score_less(left: Score, right: Score) -> bool {
    left.overflow < right.overflow
        || (left.overflow == right.overflow && left.linefeeds < right.linefeeds)
}

#[cfg(test)]
pub(crate) fn score_at(pieces: &[Piece], index: usize) -> Option<Score> {
    match render(pieces, index) {
        Some(source) => measure(&source),
        None => None,
    }
}

#[cfg(test)]
pub(crate) fn search(pieces: &[Piece], admitted: &[bool]) -> Option<Option<Winner>> {
    if max_size(pieces).is_none() {
        return None;
    }
    let count = match layout_count(pieces, usize::MAX) {
        Some(count) => count,
        None => return None,
    };
    if admitted.len() != count {
        return None;
    }
    let mut best: Option<Winner> = None;
    let mut index = 0;
    let mut valid = true;
    while index < count && valid {
        if admitted[index] {
            match score_at(pieces, index) {
                None => valid = false,
                Some(score) => {
                    let improve = match best {
                        None => true,
                        Some(previous) => score_less(score, previous.score),
                    };
                    if improve {
                        best = Some(Winner { index, score });
                    }
                }
            }
        }
        index += 1;
    }
    if valid { Some(best) } else { None }
}
