use crate::canonical_core::{Piece, Score};
use crate::ranked_core::{COLUMNS, best_branch};
use crate::{Error, ErrorKind, Result};

const MAX_STATES: usize = 16_000_000;

pub(crate) fn plan(pieces: &[Piece]) -> Result<Vec<Vec<Score>>> {
    if pieces.len() >= MAX_STATES / COLUMNS {
        return Err(Error::new(
            ErrorKind::Incomplete,
            format!("ranked layout table exceeds {MAX_STATES} column states; no output produced"),
        ));
    }
    let zero = Score {
        overflow: 0,
        linefeeds: 0,
    };
    let mut rows = vec![vec![zero; COLUMNS]; pieces.len() + 1];
    for i in (0..pieces.len()).rev() {
        for column in 0..COLUMNS {
            rows[i][column] = best_branch(&pieces[i], column, &rows[i + 1])
                .ok_or_else(|| {
                    Error::new(
                        ErrorKind::Frontend,
                        "ranked layout cost arithmetic overflow",
                    )
                })?
                .0;
        }
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{canonical_core, ranked_core};

    fn text(s: &str) -> Vec<u32> {
        s.chars().map(u32::from).collect()
    }

    #[test]
    fn certified_plan_matches_exhaustive_rank_including_multiline_and_unicode() {
        for width in [0, 40, 95, 100, 110] {
            let mut pieces = vec![Piece {
                flat: vec![],
                broken: None,
                item: text(&"α".repeat(width)),
            }];
            for item in ["β", "longer", "\"first\nsecond\"", "界", "tail"] {
                pieces.push(Piece {
                    flat: text(" "),
                    broken: Some(text("\n  ")),
                    item: text(item),
                });
            }
            pieces.push(Piece {
                flat: text("\n"),
                broken: None,
                item: vec![],
            });
            let count = canonical_core::layout_count(&pieces, usize::MAX).unwrap();
            let expected = canonical_core::search(&pieces, &vec![true; count])
                .unwrap()
                .unwrap();
            let rows = plan(&pieces).unwrap();
            let (output, _) = ranked_core::emit(&pieces, &rows).unwrap();
            assert_eq!(
                output,
                canonical_core::render(&pieces, expected.index).unwrap()
            );
        }
    }

    #[test]
    fn malformed_or_falsified_certificates_are_rejected() {
        let pieces = [Piece {
            flat: text(" "),
            broken: Some(text("\n")),
            item: text("word"),
        }];
        let mut rows = plan(&pieces).unwrap();
        rows[0][0].linefeeds += 1;
        assert!(ranked_core::emit(&pieces, &rows).is_none());
        let mut rows = plan(&pieces).unwrap();
        rows[1][70].overflow = 1;
        assert!(ranked_core::emit(&pieces, &rows).is_none());
        let mut rows = plan(&pieces).unwrap();
        rows[0].pop();
        assert!(ranked_core::emit(&pieces, &rows).is_none());
        assert!(ranked_core::emit(&pieces, &[]).is_none());
    }

    #[test]
    fn column_saturation_preserves_overflow_after_long_lines() {
        let line = text(&format!("{}\n{}", "x".repeat(150), "α".repeat(110)));
        let state = ranked_core::advance(&line, 0).unwrap();
        assert_eq!(state.column, 100);
        assert_eq!(state.score, canonical_core::measure(&line).unwrap());
        assert!(ranked_core::advance(&line, 101).is_none());
    }

    #[test]
    fn excessive_dynamic_state_space_fails_before_allocation() {
        let pieces: Vec<_> = (0..MAX_STATES / COLUMNS)
            .map(|_| Piece {
                flat: vec![],
                broken: None,
                item: vec![],
            })
            .collect();
        assert_eq!(plan(&pieces).err().unwrap().kind, ErrorKind::Incomplete);
    }
}
