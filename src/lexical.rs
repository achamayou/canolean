//! Token-boundary safety, as layout rules on neighbouring items: an empty
//! separator must not let two items be read as different tokens, and a line
//! comment must be followed by a line break.
//!
//! Separating two tokens never changes how either is read, so the rules only
//! ask for whitespace. They ask for it wherever joining could change what
//! Lean's tokenizer reads, and that errs on the side of asking:
//!
//! * A comment starts at `--` or `/-` wherever a token could start.
//! * A symbol is the longest entry that the text starts with in the token
//!   table Lean reads it with: the table of the grammar in force there. An
//!   entry may run across several items, as `+1]` does across `+`, `1` and
//!   `]`. It is read only when all the gaps it runs across are empty, so
//!   the rule asks for whitespace in one of them.
//! * An identifier runs on through the characters that can continue one,
//!   and through a `.` when the start of an identifier follows it. A number
//!   runs on through them too, and through a `.` unless another `.` follows.
//!   The characters are those of Lean's own `isIdFirst` and `isIdRest`,
//!   which the grammar data records. When the `.` ends its token, what
//!   follows is not known here, and the rule asks for whitespace. A keyword
//!   that ends in a character no identifier holds, such as `trace[`, does
//!   not run on: Lean takes the entry of the token table over the
//!   identifier it starts with. An `r` runs on into a `"` or a `#`, which
//!   make it a raw string literal.
//!
//! Where the grammar requires a gap to be empty (a `noWs` guard on the path
//! the parser took), the accepted input had the same adjacent text and the
//! tokenizer already split it there. What follows such a run can still
//! change how its first token is read, so the run is looked at as a whole.

use crate::grammar::Grammar;
use crate::layout_core::{Atom, Guard};
use crate::obligations::Clause;
use crate::source::{Item, ItemKind};
use std::collections::HashSet;

/// Whether the scalar can continue an identifier or a number.
fn continues(grammar: &Grammar, c: char) -> bool {
    grammar.id_rest(c) || c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '»' | '«')
}

/// Whether the token is read by the identifier or number scanner, which
/// goes on through any character that continues an identifier.
fn word(grammar: &Grammar, text: &str) -> bool {
    text.chars().next().is_some_and(|c| {
        grammar.id_first(c) || c.is_alphanumeric() || matches!(c, '_' | '«' | '\'' | '`')
    })
}

/// How many items after `read` an entry of the token table longer than
/// `read` runs through, when nothing separates them: the fewest, over the
/// entries that start with `read` and go on as the items in `following` do.
/// Lean reads the longest entry the text starts with, so it reads that one
/// in place of `read` when every gap up to the last of those items is empty.
/// Where the items run out before the entry does, the entry is counted,
/// unless the file ends there (`ended`).
fn longer(read: &str, following: &[&str], ended: bool, tokens: &HashSet<String>) -> Option<usize> {
    let reach = |token: &String| {
        let mut rest = &token[read.len()..];
        for (index, text) in following.iter().enumerate() {
            if text.starts_with(rest) {
                return Some(index + 1);
            }
            rest = rest.strip_prefix(text)?;
        }
        (!ended).then_some(following.len())
    };
    tokens
        .iter()
        .filter(|token| token.len() > read.len() && token.starts_with(read))
        .filter_map(reach)
        .min()
}

/// Whether the scanner that reads `left` would go on into `right` when
/// nothing separates them, or would start a comment there.
fn runs_on(left: &str, right: &str, grammar: &Grammar) -> bool {
    let (Some(last), Some(first)) = (left.chars().next_back(), right.chars().next()) else {
        return false;
    };
    // Lean skips comments before every token.
    if (left == "-" || left == "/") && first == '-' {
        return true;
    }
    // `r"…"` and `r#"…"#` are raw string literals.
    if left == "r" && matches!(first, '"' | '#') {
        return true;
    }
    // A keyword such as `trace[` starts as an identifier and ends in a
    // character that cannot continue one. The identifier scanner stopped
    // before that character, and Lean took the entry of the token table,
    // which is at least as long (`mkIdResult`), whatever follows it.
    let keyword = left.starts_with(|c: char| grammar.id_first(c)) && !continues(grammar, last);
    if word(grammar, left) && !keyword {
        if continues(grammar, first) {
            return true;
        }
        if first == '.' {
            // An identifier runs on through a `.` that the start of an
            // identifier follows (`isIdCont`), and a number through a `.`
            // that no second `.` follows (`decimalNumberFn`).
            let number = left.starts_with(|c: char| c.is_ascii_digit());
            let runs_on = match right.chars().nth(1) {
                // What follows the `.` is in the next token.
                None => true,
                Some(second) if number => second != '.',
                Some(second) => grammar.id_first(second) || second == '«',
            };
            if runs_on {
                return true;
            }
        }
    }
    continues(grammar, last) && word(grammar, left) && word(grammar, right)
}

/// Whether `first` is still read as that token when `right` directly follows
/// `between`, the text that the grammar keeps adjacent to `first`.
fn separate_after(
    first: &str,
    between: &str,
    right: &str,
    tokens: &HashSet<String>,
    grammar: &Grammar,
) -> bool {
    let (Some(next), Some(start)) = (between.chars().next(), right.chars().next()) else {
        return true;
    };
    // After the token, the scanner of an identifier or a number looks one
    // character past a `.`, and two past an exponent mark. If the run ends
    // sooner, what follows it decides.
    let looks = if next == '.' {
        2
    } else if continues(grammar, next) {
        3
    } else {
        0
    };
    if word(grammar, first)
        && between.chars().count() < looks
        && (continues(grammar, start)
            || grammar.id_first(start)
            || matches!(start, '.' | '+' | '-'))
    {
        return false;
    }
    longer(&format!("{first}{between}"), &[right], false, tokens).is_none()
}

/// How many items a longer entry of the token table may run through.
const REACH: usize = 8;

/// The rules that keep every item boundary where it is. `rules` holds the
/// rules already derived from the grammar: a gap they require to be empty is
/// left alone. `tables[item]` is the token table Lean read the item with.
pub(crate) fn clauses(
    items: &[Item],
    rules: &[Clause],
    grammar: &Grammar,
    tables: &[&HashSet<String>],
) -> Vec<Clause> {
    let tight: HashSet<usize> = rules
        .iter()
        .filter_map(|clause| match clause.atoms.as_slice() {
            [atom]
                if atom.guard == Guard::NoWs
                    && atom.expect
                    && atom.anchor.is_some_and(|left| left + 1 == atom.token) =>
            {
                Some(atom.token)
            }
            _ => None,
        })
        .collect();
    let mut result = Vec::new();
    let first_line = |item: &Item| item.text.lines().next().unwrap_or_default().to_owned();
    for item in items {
        if item.text.ends_with('\r') {
            // Lean reads a carriage return and a line feed as one line feed,
            // so a line break after the item would change it. No layout is
            // allowed: the clause has no atom. Lean read the input, which
            // breaks it like any other layout, so it is not necessary.
            result.push(Clause {
                atoms: Vec::new(),
                origin: format!(
                    "tokens: `{}` ends in a carriage return",
                    item.text.trim_end()
                ),
                necessary: false,
            });
        } else if item.text.contains("\r\n") {
            // One pass of Lean's CRLF normalization left CRLF inside the item
            // (from `\r\r\n`), so reparsing the emitted item would change it.
            result.push(Clause {
                atoms: Vec::new(),
                origin: format!(
                    "tokens: `{}` contains a carriage return before a line feed",
                    first_line(item).trim_end()
                ),
                necessary: false,
            });
        }
    }
    for index in 1..items.len() {
        let (left, right) = (&items[index - 1], &items[index]);
        let ws = |token: usize| Atom {
            guard: Guard::Ws,
            token,
            anchor: Some(token - 1),
            expect: true,
            after_break: false,
        };
        if left.kind == ItemKind::LineComment {
            let atom = Atom {
                guard: Guard::Linebreak,
                ..ws(index)
            };
            result.push(Clause {
                atoms: vec![atom],
                origin: format!(
                    "tokens: line comment `{}` ends at a line break",
                    first_line(left)
                ),
                necessary: true,
            });
        }
        if tight.contains(&index) {
            continue;
        }
        let comment = left.kind != ItemKind::Token || right.kind != ItemKind::Token;
        // What follows a token cannot change how it is read, except by
        // completing a longer entry of the table it is read with. That
        // takes every gap the entry runs across to be empty.
        let following: Vec<&str> = items[index..]
            .iter()
            .take(REACH)
            .map(|item| item.text.as_str())
            .collect();
        let ended = index + following.len() == items.len();
        let mut gaps = if comment || left.text.is_empty() || right.text.is_empty() {
            comment.then_some(1)
        } else if runs_on(&left.text, &right.text, grammar) {
            Some(1)
        } else {
            longer(&left.text, &following, ended, tables[index - 1])
        };
        // The tokens before `left` that the grammar keeps adjacent to it.
        // What follows the run can change how its first token is read.
        let mut start = index - 1;
        let mut run = String::new();
        while gaps != Some(1) && tight.contains(&start) && items[start - 1].kind == ItemKind::Token
        {
            run.insert_str(0, &items[start].text);
            start -= 1;
            if !separate_after(
                &items[start].text,
                &run,
                &right.text,
                tables[start],
                grammar,
            ) {
                gaps = Some(1);
            }
        }
        match gaps {
            Some(1) => result.push(Clause {
                atoms: vec![ws(index)],
                origin: format!(
                    "tokens: `{}` and `{}` are read differently when joined",
                    first_line(left),
                    first_line(right)
                ),
                // Not every such pair is read differently, a token before a
                // comment for one.
                necessary: false,
            }),
            Some(gaps) => result.push(Clause {
                atoms: (index..index + gaps).map(ws).collect(),
                origin: format!(
                    "tokens: `{}` and the {gaps} items after it are read differently when joined",
                    first_line(left)
                ),
                necessary: false,
            }),
            None => {}
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::{longer, runs_on, separate_after};
    use crate::grammar::Grammar;
    use std::collections::HashSet;

    /// Whether `left` and `right` are still read as these two tokens when
    /// nothing separates them, whatever follows `right`.
    fn separate(left: &str, right: &str, tokens: &HashSet<String>, grammar: &Grammar) -> bool {
        !runs_on(left, right, grammar) && longer(left, &[right], false, tokens).is_none()
    }

    fn tokens() -> HashSet<String> {
        [
            "-", "--", "->", "<", "<-", "(", ")", ".", "..", "/", "fun", "!", "¬", "[", "{", "{}",
            ";", ">", "<;>", "+", "+1]",
        ]
        .iter()
        .map(|token| (*token).to_owned())
        .collect()
    }

    /// What the rules take the token table to be. Whitespace ends a token,
    /// so no entry has any in it. Lean reads a string, a character or a
    /// number before it looks at the table, so no entry starts as one.
    #[test]
    fn the_token_table_is_what_the_rules_take_it_to_be() {
        let grammar = Grammar::bundled().unwrap();
        for token in &grammar.tokens {
            assert!(
                !token.is_empty() && !token.contains(char::is_whitespace),
                "{token:?}"
            );
            assert!(
                !token.starts_with(|c: char| matches!(c, '"' | '\'') || c.is_ascii_digit()),
                "{token:?}"
            );
        }
    }

    #[test]
    fn a_longer_token_is_read_when_every_gap_it_runs_across_is_empty() {
        let tokens = tokens();
        // `+1]` ends the notation `-[n+1]`. It is read in place of `+` when
        // `1` and `]` both follow directly.
        assert_eq!(longer("+", &["1", "]", "x"], false, &tokens), Some(2));
        assert_eq!(longer("+", &["1", ")", "x"], false, &tokens), None);
        assert_eq!(longer("+", &["1]"], false, &tokens), Some(1));
        assert_eq!(longer("<", &[";", ">"], true, &tokens), Some(2));
        // The shortest such run counts: `<-` before `<;>`.
        assert_eq!(longer("<", &["-", ">"], true, &tokens), Some(1));
        // Nothing follows the end of the file. Elsewhere, the items that
        // are not looked at may complete the entry.
        assert_eq!(longer("+", &["1"], true, &tokens), None);
        assert_eq!(longer("+", &["1"], false, &tokens), Some(1));
    }

    #[test]
    fn joined_tokens_keep_their_boundaries() {
        let grammar = Grammar::bundled().unwrap();
        let tokens = tokens();
        for (left, right) in [
            ("(", "x"),
            ("x", ")"),
            ("x", "["),
            ("-", "x"),
            ("!", "x"),
            ("¬", "p"),
            ("(", "-"),
            ("]", "?"),
            // No identifier starts after these dots, and the number is
            // followed by a range.
            ("x", "...*"),
            ("x", ".{"),
            ("1", ".."),
            // A keyword that ends in a symbol is read from the token table,
            // whatever follows.
            ("trace[", "compiler.ir"),
            ("binop%", "HAdd.hAdd"),
            ("json%", "{"),
        ] {
            assert!(separate(left, right, &tokens, grammar), "{left}{right}");
        }
        for (left, right) in [
            ("-", "-x"),
            ("/", "-"),
            ("x", "y"),
            ("x", "1"),
            ("1", "x"),
            ("x", ".y"),
            ("x", "."),
            ("1", "."),
            ("1", ".5"),
            ("1", ".{"),
            ("<", "-"),
            ("-", ">"),
            (".", "."),
            ("fun", "x"),
            ("{", "}"),
            // Letter-like symbols continue an identifier for Lean, though
            // they are not letters.
            ("x", "℃"),
            ("ℵ", "x"),
            // A name literal and a raw string literal.
            ("`", "x"),
            ("r", "\"x\""),
            ("r", "#\"x\"#"),
        ] {
            assert!(!separate(left, right, &tokens, grammar), "{left}{right}");
        }
    }

    #[test]
    fn a_token_is_read_with_what_follows_its_adjacent_neighbours() {
        let grammar = Grammar::bundled().unwrap();
        let tokens = tokens();
        // `x.` followed by `y` is the identifier `x.y`, and `1.` followed by
        // `5` is a number; `<;` followed by `>` is the token `<;>`.
        for (first, between, right) in [
            ("x", ".", "y"),
            ("1", ".", "5"),
            ("x", ".", "«y»"),
            ("<", ";", ">"),
        ] {
            assert!(
                !separate_after(first, between, right, &tokens, grammar),
                "{first}{between}{right}"
            );
        }
        for (first, between, right) in [
            ("x", ".", ")"),
            ("x", ".1.2", "y"),
            ("x", ".1", "y"),
            ("f", ".{", "w"),
            ("(", ")", "x"),
            ("x", "[", "y"),
        ] {
            assert!(
                separate_after(first, between, right, &tokens, grammar),
                "{first}{between}{right}"
            );
        }
    }
}
