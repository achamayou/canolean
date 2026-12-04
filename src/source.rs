use crate::frontend::{Available, Parsed, Syntax};
use crate::grammar::Grammar;
use crate::layout::{Boundary, Role};
use crate::{Error, ErrorKind, Result};
use std::borrow::Cow;
use std::ops::Range;

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ItemKind {
    Token,
    LineComment,
    BlockComment,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Item {
    pub(crate) kind: ItemKind,
    pub(crate) text: String,
    pub(crate) opaque: bool,
}

/// The syntax after an `open … in`: the tokens it holds, numbered in source
/// order, and the grammar Lean read them with.
#[derive(Debug)]
pub(crate) struct Zone {
    pub(crate) tokens: Range<usize>,
    pub(crate) grammar: usize,
}

/// The grammars Lean read a module with, and where each was in force.
pub(crate) struct Reading {
    pub(crate) grammars: Vec<Available>,
    /// The grammar of the header.
    pub(crate) header: usize,
    /// The grammar each command starts with.
    pub(crate) uses: Vec<usize>,
    pub(crate) zones: Vec<Zone>,
}

pub(crate) struct Module {
    pub(crate) tree: Syntax,
    pub(crate) items: Vec<Item>,
    pub(crate) gaps: Vec<String>,
    pub(crate) reading: Reading,
    pub(crate) grammar: Cow<'static, Grammar>,
}

fn unsupported(message: &str) -> Error {
    Error::new(ErrorKind::Unsupported, message)
}

fn trivia(
    source: &str,
    range: Range<usize>,
    items: &mut Vec<(ItemKind, Range<usize>)>,
) -> Result<()> {
    let bytes = source.as_bytes();
    let mut pos = range.start;
    while pos < range.end {
        if matches!(bytes[pos], b' ' | b'\n' | b'\t' | b'\r') {
            pos += 1;
            continue;
        }
        let start = pos;
        if bytes[pos..range.end].starts_with(b"--") {
            while pos < range.end && bytes[pos] != b'\n' {
                pos += 1;
            }
            items.push((ItemKind::LineComment, start..pos));
        } else if bytes[pos..range.end].starts_with(b"/-") {
            if bytes[pos..range.end].starts_with(b"/--")
                || bytes[pos..range.end].starts_with(b"/-!")
            {
                return Err(unsupported("documentation tokens in a trivia gap"));
            }
            pos += 2;
            let mut depth = 1usize;
            while depth != 0 {
                if pos == range.end {
                    return Err(unsupported("unterminated block comment in a trivia gap"));
                }
                if bytes[pos..range.end].starts_with(b"/-") {
                    depth += 1;
                    pos += 2;
                } else if bytes[pos..range.end].starts_with(b"-/") {
                    depth -= 1;
                    pos += 2;
                } else {
                    pos += 1;
                }
            }
            items.push((ItemKind::BlockComment, start..pos));
        } else {
            return Err(unsupported("non-trivia input between Lean syntax leaves"));
        }
    }
    Ok(())
}

impl Module {
    pub(crate) fn from_parsed(source: &str, parsed: Parsed) -> Result<Self> {
        let source = crate::normalize_line_endings(source);
        // A zone starts at a token and ends with one.
        let zones = parsed
            .zones
            .iter()
            .map(|zone| {
                let start = parsed
                    .leaves
                    .binary_search_by_key(&zone.bytes.start, |leaf| leaf.range.start);
                let last = parsed
                    .leaves
                    .binary_search_by_key(&zone.bytes.end, |leaf| leaf.range.end);
                match (start, last) {
                    (Ok(start), Ok(last)) if start <= last => Ok(Zone {
                        tokens: start..last + 1,
                        grammar: zone.grammar,
                    }),
                    _ => Err(Error::new(
                        ErrorKind::Frontend,
                        "the syntax after `open … in` does not start and end at source tokens",
                    )),
                }
            })
            .collect::<Result<Vec<_>>>()?;
        let reading = Reading {
            grammars: parsed.grammars,
            header: parsed.header,
            uses: parsed.uses,
            zones,
        };
        let mut ranges: Vec<(ItemKind, Range<usize>, bool)> = Vec::new();
        let mut end = 0;
        for leaf in parsed.leaves {
            if leaf.range.start < end || source.get(leaf.range.clone()) != Some(leaf.text.as_str())
            {
                return Err(Error::new(
                    ErrorKind::Unsupported,
                    format!(
                        "Lean syntax leaf at bytes {}..{} does not match the ordered source lexemes (previous end: {end})",
                        leaf.range.start, leaf.range.end
                    ),
                ));
            }
            let mut gap_items = Vec::new();
            trivia(&source, end..leaf.range.start, &mut gap_items)?;
            for (kind, range) in gap_items {
                ranges.push((kind, range, false));
            }
            end = leaf.range.end;
            ranges.push((ItemKind::Token, leaf.range, leaf.opaque));
        }
        let mut tail_items = Vec::new();
        trivia(&source, end..source.len(), &mut tail_items)?;
        for (kind, range) in tail_items {
            ranges.push((kind, range, false));
        }
        let mut items = Vec::with_capacity(ranges.len());
        let mut gaps = Vec::with_capacity(ranges.len() + 1);
        end = 0;
        for (kind, range, opaque) in ranges {
            gaps.push(source[end..range.start].to_owned());
            items.push(Item {
                kind,
                text: source[range.clone()].to_owned(),
                opaque,
            });
            end = range.end;
        }
        gaps.push(source[end..].to_owned());
        let bundled = Grammar::bundled()?;
        let grammar = if parsed.extra_grammar.is_empty() {
            Cow::Borrowed(bundled)
        } else {
            Cow::Owned(bundled.extend(&parsed.extra_grammar)?)
        };
        let module = Self {
            tree: parsed.tree,
            items,
            gaps,
            reading,
            grammar,
        };
        if module.source() != *source {
            return Err(Error::new(
                ErrorKind::Frontend,
                "lossless source reconstruction failed",
            ));
        }
        Ok(module)
    }

    fn source(&self) -> String {
        let mut result = String::new();
        for (gap, item) in self.gaps.iter().zip(&self.items) {
            result.push_str(gap);
            result.push_str(&item.text);
        }
        result.push_str(&self.gaps[self.items.len()]);
        result
    }

    pub(crate) fn token_count(&self) -> usize {
        self.items
            .iter()
            .filter(|item| item.kind == ItemKind::Token)
            .count()
    }

    pub(crate) fn source_columns(&self) -> Vec<usize> {
        let mut cols = Vec::with_capacity(self.items.len());
        let mut col = 0usize;
        let advance = |text: &str, col: &mut usize| {
            if let Some((_, tail)) = text.rsplit_once('\n') {
                *col = tail.chars().count();
            } else {
                *col += text.chars().count();
            }
        };
        for (gap, item) in self.gaps.iter().zip(&self.items) {
            advance(gap, &mut col);
            cols.push(col);
            advance(&item.text, &mut col);
        }
        cols
    }

    pub(crate) fn same_contents(&self, other: &Self) -> bool {
        self.tree == other.tree
            && self.items.len() == other.items.len()
            && self.items.iter().zip(&other.items).all(|(a, b)| {
                a.kind == b.kind && a.opaque == b.opaque && (a.opaque || a.text == b.text)
            })
    }

    pub(crate) fn roles(&self, code: &[Boundary]) -> Vec<Role> {
        let mut roles = Vec::with_capacity(self.items.len() + 1);
        let mut token_gap = 0;
        for index in 0..=self.items.len() {
            if index != 0 && self.items[index - 1].kind == ItemKind::Token {
                token_gap += 1;
            }
            roles.push(if self.items.is_empty() || index == self.items.len() {
                Role::FileEnd
            } else if index == 0 {
                Role::FileStart
            } else if self.items[index - 1].kind == ItemKind::LineComment {
                let boundary = code[token_gap];
                if self.items[index].kind == ItemKind::Token
                    && matches!(
                        boundary.role,
                        Role::Command
                            | Role::Import
                            | Role::Documentation
                            | Role::Block(_)
                            | Role::Peer(_)
                    )
                {
                    boundary.role
                } else {
                    Role::Peer(boundary.base + 2)
                }
            } else {
                let boundary = code[token_gap];
                let left_token = self.items[index - 1].kind == ItemKind::Token;
                let right_token = self.items[index].kind == ItemKind::Token;
                if right_token
                    && (left_token
                        || matches!(
                            boundary.role,
                            Role::Command
                                | Role::Import
                                | Role::Documentation
                                | Role::Block(_)
                                | Role::Peer(_)
                        ))
                {
                    boundary.role
                } else {
                    Role::Flow(boundary.base)
                }
            });
        }
        roles
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_comments_and_line_terminators_are_exact_items() {
        let source = " /- outer /- inner -/ end -/ -- tail\r\n ";
        let mut spans = Vec::new();
        trivia(source, 0..source.len(), &mut spans).unwrap();
        assert_eq!(spans.len(), 2);
        assert_eq!(spans[0].0, ItemKind::BlockComment);
        assert_eq!(&source[spans[0].1.clone()], "/- outer /- inner -/ end -/");
        assert_eq!(spans[1].0, ItemKind::LineComment);
        assert_eq!(&source[spans[1].1.clone()], "-- tail\r");
    }

    #[test]
    fn non_trivia_and_unterminated_comments_are_not_ignored() {
        for source in ["unclaimed", "/- never closed", "\u{a0}", "/-- docs -/"] {
            assert!(trivia(source, 0..source.len(), &mut Vec::new()).is_err());
        }
    }
}
