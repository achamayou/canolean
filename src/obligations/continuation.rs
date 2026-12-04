//! What a parser the tree did not take could have done with the next tokens.
//!
//! A parser is followed across the tokens ahead for every outcome its guards
//! could have. A *way* is one such reading, with what it assumes of the
//! layout. The walk may find ways the parser cannot take, never fewer than
//! it can. Each way that would change the result becomes a rule: no layout
//! may meet all that the way assumes.

use super::{Engine, Lexeme, MAX_PREC, Possible, code, documentation, positional};
use crate::grammar::{Body, Scope, TokenKind};
use crate::layout_core::Guard;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// A guard as a way meets it: evaluated before token `token`, against one of
/// the positions in `anchors`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Met {
    pub(super) guard: Guard,
    pub(super) token: usize,
    pub(super) anchors: Rc<Vec<Possible>>,
}

impl std::hash::Hash for Met {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (code(self.guard), self.token, &self.anchors).hash(state);
    }
}

/// What a way assumes of the layout.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Lit {
    /// The guard passes.
    Pass(Met),
    /// At least one of the guards fails.
    Fail(Vec<Met>),
}

/// The assumptions of a way, latest first.
#[derive(Clone, Default)]
pub(super) struct Lits(Option<Rc<(Lit, Lits)>>);

impl Lits {
    fn with(&self, lit: Lit) -> Self {
        Self(Some(Rc::new((lit, self.clone()))))
    }

    /// The assumptions in the order they were made.
    pub(super) fn list(&self) -> Vec<Lit> {
        let mut result = Vec::new();
        let mut current = self;
        while let Some(cell) = &current.0 {
            result.push(cell.0.clone());
            current = &cell.1;
        }
        result.reverse();
        result
    }

    fn append(&self, more: &[Lit]) -> Self {
        more.iter()
            .fold(self.clone(), |lits, lit| lits.with(lit.clone()))
    }
}

/// What every one of these ways assumes, in the order the first assumed it.
/// A way that assumes only this stands for each of them, and for ways the
/// parser cannot take: following it instead only asks more of the layout.
fn common(mut lists: impl Iterator<Item = Vec<Lit>>) -> Vec<Lit> {
    let mut shared = lists.next().unwrap_or_default();
    for list in lists {
        shared.retain(|lit| list.contains(lit));
    }
    shared
}

/// A way a parser may read the tokens ahead.
#[derive(Clone)]
pub(super) struct Way {
    pub(super) lits: Lits,
    /// The next token.
    pub(super) at: usize,
    /// The precedence of what was read last, as `checkLhsPrec` sees it.
    pub(super) lhs: u32,
}

/// What a parser is run with.
#[derive(Clone)]
pub(super) struct Context {
    /// The positions that may be saved.
    anchors: Rc<Vec<Possible>>,
    /// The precedence the enclosing category parser was called with.
    prec: u32,
    /// Whether the parser can back out after reading a token.
    deep: bool,
}

#[derive(Default)]
pub(super) struct Paths {
    /// What the ways that already change the result assume: they read a
    /// token the parser may not read, or cannot be followed further.
    pub(super) open: Vec<Lits>,
    /// The ways through the whole parser.
    pub(super) through: Vec<Way>,
}

/// The ways a category call can go from a token, with what they assume from
/// there on.
#[derive(Default)]
pub(super) struct Ends {
    open: Vec<Vec<Lit>>,
    through: Vec<(usize, u32, Vec<Lit>)>,
}

/// A category call: the category, the precedence, the first token, the
/// positions that may be saved, the forbidden tokens, and the first token
/// the parser may not read.
pub(super) type Key<'a> = (&'a str, u32, usize, Rc<Vec<Possible>>, Vec<String>, usize);

/// How many ways are followed on from one token before they are followed as
/// one, and how many ways of changing the result are ruled out one by one.
const WIDTH: usize = 12;
const BREADTH: usize = 256;

/// Drops the ways that repeat another. Then, where more than `WIDTH` stand
/// at the same token, they are replaced by one that assumes only what they
/// all assume (`common`).
///
/// Without this the ways can multiply at every token, where a guard that
/// nothing decides lets the parser go on in two ways: each `|` after nested
/// `match`es may be an alternative of any of them.
fn distinct(ways: &mut Vec<Way>) {
    if ways.len() <= 1 {
        return;
    }
    let mut seen = HashSet::new();
    ways.retain(|way| seen.insert((way.at, way.lhs, way.lits.list())));
    if ways.len() <= WIDTH {
        return;
    }
    let mut counts: HashMap<(usize, u32), usize> = HashMap::new();
    for way in ways.iter() {
        *counts.entry((way.at, way.lhs)).or_default() += 1;
    }
    if counts.values().all(|&count| count <= WIDTH) {
        return;
    }
    // The first way of each crowd, in `kept`, with what the crowd assumes.
    let mut kept: Vec<Way> = Vec::new();
    let mut crowds: Vec<(usize, Vec<Lit>)> = Vec::new();
    for way in ways.drain(..) {
        if counts[&(way.at, way.lhs)] <= WIDTH {
            kept.push(way);
            continue;
        }
        let list = way.lits.list();
        match crowds
            .iter_mut()
            .find(|(first, _)| kept[*first].at == way.at && kept[*first].lhs == way.lhs)
        {
            Some((_, shared)) => shared.retain(|lit| list.contains(lit)),
            None => {
                crowds.push((kept.len(), list));
                kept.push(way);
            }
        }
    }
    for (first, shared) in crowds {
        kept[first].lits = Lits::default().append(&shared);
    }
    *ways = kept;
}

/// What a parser does before it reads a token, once the guards met on the
/// way pass.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Spine {
    /// It reads the next token.
    Consumes,
    /// It ends without reading one.
    Passes,
    /// It does one or the other.
    Succeeds,
    /// It fails without reading one, whatever the layout.
    Refuses,
    /// It reads on or fails where it started, never in between.
    Backs,
    /// Anything.
    Unknown,
}

/// How a parser may fail before it reads a token.
enum Refusal {
    Never,
    /// Exactly when one of these guards fails.
    When(Vec<Met>),
    /// Possibly whatever the layout.
    Always,
}

/// What a parser does with the tokens ahead, when no layout the rules allow
/// changes it.
enum Sure {
    /// It reads up to this token.
    Reads(usize),
    /// It fails where it started.
    Refuses,
    /// It fails after reading a token.
    Breaks,
    Unsure,
}

/// The guards a sequence starts with, and the rest of it.
fn guarded(body: &Body) -> (Vec<Guard>, &[Body]) {
    let items = match body {
        Body::Seq(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    let guards: Vec<Guard> = items
        .iter()
        .map_while(|item| match item {
            Body::Guard(guard) => Some(*guard),
            _ => None,
        })
        .collect();
    (guards.clone(), &items[guards.len()..])
}

impl<'a, 't> Engine<'a, 't> {
    fn context(&self, deep: bool) -> Context {
        Context {
            anchors: Rc::new(self.anchors()),
            prec: self.prec(),
            deep,
        }
    }

    fn met(&self, guard: Guard, token: usize, cx: &Context) -> Met {
        let anchors = if positional(guard) {
            cx.anchors.clone()
        } else {
            self.unanchored.clone()
        };
        Met {
            guard,
            token,
            anchors,
        }
    }

    /// Whether the guard is known to pass in every layout the rules allow.
    fn settled(&self, met: &Met) -> bool {
        !self.settled.is_empty()
            && met.anchors.iter().all(|possible| {
                self.settled
                    .contains(&possible.check(met.guard, met.token, true))
            })
    }

    /// Whether the guard is known to fail in every layout the rules allow.
    fn refuted(&self, met: &Met) -> bool {
        !self.refuted.is_empty()
            && met.anchors.iter().all(|possible| {
                self.refuted
                    .contains(&possible.check(met.guard, met.token, false))
            })
    }

    /// The outcome of a guard that no layout the rules allow changes.
    fn decided(&self, met: &Met) -> Option<bool> {
        if positional(met.guard) {
            if met
                .anchors
                .iter()
                .all(|possible| possible.anchor == Some(met.token))
            {
                // Compared with its own position: only `colGt` fails.
                return Some(met.guard != Guard::ColGt);
            }
            if met.anchors.iter().all(|possible| possible.anchor.is_none()) {
                return Some(true);
            }
        }
        if self.spaced.contains(&met.token) {
            match met.guard {
                Guard::Ws => return Some(true),
                Guard::NoWs => return Some(false),
                _ => {}
            }
        }
        if self.settled(met) {
            return Some(true);
        }
        if self.refuted(met) {
            return Some(false);
        }
        // `ws` and `noWs` look at the same whitespace, and one of them
        // passes.
        let opposite = match met.guard {
            Guard::Ws => Guard::NoWs,
            Guard::NoWs => Guard::Ws,
            _ => return None,
        };
        if self
            .settled
            .contains(&Possible::none().check(opposite, met.token, true))
        {
            return Some(false);
        }
        if self
            .refuted
            .contains(&Possible::none().check(opposite, met.token, false))
        {
            return Some(true);
        }
        None
    }

    /// Whether the token at `index` is a documentation comment of this kind.
    /// The comment is one token, whatever is in it.
    fn documented(&self, kind: &str, index: usize) -> bool {
        self.tokens
            .get(index)
            .is_some_and(|token| Some(token.text.as_str()) == documentation(kind))
    }

    /// How much of `text` the scanner of an identifier reads from its start
    /// (`identFnAux`): parts that begin as an identifier does and go on
    /// through the characters that continue one, or are quoted in `«»`,
    /// with a `.` between two parts.
    fn identifier(&self, text: &str) -> usize {
        let mut end = 0;
        loop {
            let rest = &text[end..];
            let part = match rest.chars().next() {
                Some('«') => rest
                    .find('»')
                    .map_or(rest.len(), |close| close + '»'.len_utf8()),
                Some(first) if self.grammar.id_first(first) => {
                    let after = rest
                        .char_indices()
                        .skip(1)
                        .find(|(_, c)| !self.grammar.id_rest(*c));
                    after.map_or(rest.len(), |(at, _)| at)
                }
                _ => return end,
            };
            end += part;
            // A `.` leads on to another part if one starts after it.
            let mut after = text[end..].chars();
            let dotted = after.next() == Some('.');
            if !(dotted
                && after
                    .next()
                    .is_some_and(|c| self.grammar.id_first(c) || c == '«'))
            {
                return end;
            }
            end += 1;
        }
    }

    /// Whether the parser of one token may read the token at `index`.
    pub(super) fn fits(&self, body: &Body, index: usize) -> bool {
        let Some(token) = self.tokens.get(index) else {
            return false;
        };
        if self.alien(index) {
            return true;
        }
        // Three parsers read the text itself, without the tokenizer and its
        // table. To `rawIdent` a keyword is an identifier like any other,
        // forbidden or not. `hexnum` reads the hexadecimal digits that a
        // word or a number starts with, and the tokenizer reads its text as
        // one of those, of which any parser may then read a part.
        let text = token.text.as_str();
        match (body, token.lexeme) {
            (_, Lexeme::Other) => return true,
            (
                Body::Tok(TokenKind::RawIdent),
                Lexeme::Atom | Lexeme::Ident | Lexeme::Literal(TokenKind::Hexnum),
            ) => return self.identifier(text) != 0,
            (Body::Tok(TokenKind::Hexnum), _) => {
                return text.starts_with(|c: char| c.is_ascii_hexdigit());
            }
            // A raw character is read from the text, whatever token it starts.
            (Body::RawCh(start), _) => return text.starts_with(start.as_str()),
            (_, Lexeme::Literal(TokenKind::Hexnum)) => return true,
            _ => {}
        }
        if self
            .forbidden
            .last()
            .is_some_and(|forbidden| forbidden.contains(&token.text))
        {
            return false;
        }
        let symbol = match body {
            Body::Sym(text) | Body::NonReserved(text) => token.text == *text,
            Body::Unicode(text, ascii) => token.text == *text || token.text == *ascii,
            _ => false,
        };
        let kind = match body {
            Body::Tok(kind) => Some(*kind),
            _ => None,
        };
        let identifier = kind == Some(TokenKind::Ident);
        match token.lexeme {
            Lexeme::Ident => identifier || symbol,
            // A non-reserved word is an identifier to any other parser.
            Lexeme::Atom => symbol || (identifier && !self.reserved(&token.text)),
            // The digits of a field index are a number to any other parser,
            // which may read on after them.
            Lexeme::Literal(TokenKind::FieldIdx) => {
                matches!(
                    kind,
                    Some(TokenKind::FieldIdx | TokenKind::Num | TokenKind::Scientific)
                )
            }
            // A field index is the digits a number starts with, if the
            // first is not `0` (`fieldIdxFn`).
            Lexeme::Literal(TokenKind::Num | TokenKind::Scientific)
                if kind == Some(TokenKind::FieldIdx) =>
            {
                token.text.starts_with(|c: char| ('1'..='9').contains(&c))
            }
            Lexeme::Literal(literal) => kind == Some(literal),
            Lexeme::Other => true,
        }
    }

    /// Whether the parser of one token, reading at `index`, may read text
    /// that is not exactly the token there. A raw character may be the
    /// start of a token only. A field index is the digits at the start of a
    /// number, and a number may go on after the digits of a field index,
    /// through a `.`, an exponent or more digits. `rawIdent` reads the
    /// identifier that a keyword such as `trace[` starts with, and `hexnum`
    /// the digits a word starts with. The text of a `hexnum` is a word or a
    /// number to any other parser.
    fn partial(&self, body: &Body, index: usize) -> bool {
        let Some(token) = self.tokens.get(index) else {
            return false;
        };
        let digits = token.text.bytes().all(|byte| byte.is_ascii_digit());
        let number = matches!(
            token.lexeme,
            Lexeme::Literal(TokenKind::Num | TokenKind::Scientific)
        );
        let field = token.lexeme == Lexeme::Literal(TokenKind::FieldIdx);
        // What the scanner of a number goes on through after its digits.
        let goes_on = self.tokens.get(index + 1).is_some_and(|next| {
            next.text
                .starts_with(|c: char| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '_'))
        });
        // The text of a `hexnum` is a word or a number to any other parser.
        if token.lexeme == Lexeme::Literal(TokenKind::Hexnum)
            && !matches!(body, Body::Tok(TokenKind::Hexnum))
        {
            return true;
        }
        match body {
            Body::RawCh(text) => token.text != *text,
            Body::Tok(TokenKind::FieldIdx) => number && !digits,
            Body::Tok(TokenKind::Num) => field && goes_on,
            Body::Tok(TokenKind::Scientific) => field,
            Body::Tok(TokenKind::RawIdent) => self.identifier(&token.text) != token.text.len(),
            Body::Tok(TokenKind::Hexnum) => {
                !token.text.bytes().all(|byte| byte.is_ascii_hexdigit())
            }
            _ => false,
        }
    }

    /// How `body` could go on from `way`. A parser that has read a token
    /// cannot back out, so the walk stops at the first token it would read.
    /// Inside `atomic` and in a longest match it can (`deep`), and the walk
    /// goes on until the parser fails, ends, or reads a token it may not.
    pub(super) fn entry(&mut self, body: &'a Body, way: &Way, cx: &Context, depth: usize) -> Paths {
        let mut paths = Paths::default();
        self.spent += 1;
        if depth > 96 || self.spent > self.budget {
            paths.open.push(way.lits.clone());
            return paths;
        }
        if self.splice == Some(way.at)
            && matches!(body, Body::Scope(..) | Body::Forbid(..) | Body::Unforbid(_))
        {
            // What Lean does at the `$` of an antiquotation is known for
            // the context the category parser was called in, not for one
            // with another saved position or other forbidden tokens.
            self.splice = None;
            let paths = self.entry(body, way, cx, depth);
            self.splice = Some(way.at);
            return paths;
        }
        match body {
            Body::Guard(guard) => {
                let met = self.met(*guard, way.at, cx);
                match self.decided(&met) {
                    Some(true) => paths.through.push(way.clone()),
                    Some(false) => {}
                    None => paths.through.push(Way {
                        lits: way.lits.with(Lit::Pass(met)),
                        ..way.clone()
                    }),
                }
            }
            Body::Seq(items) => {
                let mut through = vec![way.clone()];
                for item in items {
                    let mut next = Vec::new();
                    for way in &through {
                        let step = self.entry(item, way, cx, depth + 1);
                        paths.open.extend(step.open);
                        next.extend(step.through);
                    }
                    // Every way followed counts against the budget.
                    self.spent += next.len();
                    distinct(&mut next);
                    through = next;
                    if through.is_empty() {
                        break;
                    }
                }
                paths.through = through;
            }
            Body::Alt(items) => {
                // An alternative is tried when those before it have failed
                // without reading a token.
                let mut current = Some(way.clone());
                for item in items {
                    let Some(way) = current else {
                        break;
                    };
                    let step = self.entry(item, &way, cx, depth + 1);
                    paths.open.extend(step.open);
                    paths.through.extend(step.through);
                    current = self.declined(item, &way, cx, depth);
                }
            }
            Body::Opt(inner) => {
                paths = self.entry(inner, way, cx, depth + 1);
                self.suffixed(way.at, &mut paths);
                paths.through.extend(self.declined(inner, way, cx, depth));
            }
            Body::Many(inner) if cx.deep => {
                paths = self.repeated(inner, None, way, cx, depth, true)
            }
            Body::Many1(inner) if cx.deep => {
                paths = self.repeated(inner, None, way, cx, depth, false)
            }
            Body::SepBy {
                item,
                separator,
                allow_trailing,
                nonempty,
            } if cx.deep => {
                paths = self.repeated(
                    item,
                    Some((separator, *allow_trailing)),
                    way,
                    cx,
                    depth,
                    !nonempty,
                );
            }
            Body::Many(inner) => {
                paths = self.entry(inner, way, cx, depth + 1);
                paths.through.extend(self.declined(inner, way, cx, depth));
            }
            Body::SepBy { item, nonempty, .. } => {
                paths = self.entry(item, way, cx, depth + 1);
                if !nonempty {
                    paths.through.extend(self.declined(item, way, cx, depth));
                }
            }
            Body::Node(kind, _) | Body::Lead(kind, _, _) if documentation(kind).is_some() => {
                if self.documented(kind, way.at) || self.alien(way.at) {
                    if !cx.deep || way.at >= self.limit || self.alien(way.at) {
                        paths.open.push(way.lits.clone());
                    } else {
                        paths.through.push(Way {
                            at: way.at + 1,
                            ..way.clone()
                        });
                    }
                }
            }
            Body::Many1(inner) | Body::Node(_, inner) => {
                paths = self.entry(inner, way, cx, depth + 1)
            }
            Body::Lead(_, own, inner) => {
                if cx.prec <= *own {
                    paths = self.entry(inner, way, cx, depth + 1);
                    for end in &mut paths.through {
                        end.lhs = *own;
                    }
                }
            }
            Body::Trail(_, own, required, inner) => {
                if cx.prec <= *own && way.lhs >= *required {
                    paths = self.entry(inner, way, cx, depth + 1);
                    for end in &mut paths.through {
                        end.lhs = *own;
                    }
                }
            }
            Body::Forbid(tokens, inner) => {
                let mut forbidden = self.forbidden.last().cloned().unwrap_or_default();
                forbidden.extend(tokens.split(' ').map(str::to_owned));
                self.forbidden.push(forbidden);
                paths = self.entry(inner, way, cx, depth + 1);
                self.forbidden.pop();
            }
            Body::Unforbid(inner) => {
                self.forbidden.push(Vec::new());
                paths = self.entry(inner, way, cx, depth + 1);
                self.forbidden.pop();
            }
            // What follows is read with a grammar that depends on the
            // namespaces the parser has opened on this way.
            Body::Scope(Scope::Open, _) => paths.open.push(way.lits.clone()),
            Body::Scope(kind, inner) => {
                let inside = Context {
                    anchors: Rc::new(self.scope(*kind, way.at, cx)),
                    ..cx.clone()
                };
                paths = self.entry(inner, way, &inside, depth + 1);
            }
            Body::Recover(inner) => {
                // Where the parser inside fails, Lean skips ahead and goes on.
                paths = self.entry(inner, way, cx, depth + 1);
                paths.open.push(way.lits.clone());
            }
            Body::Atomic(inner) => {
                // A failure inside is taken back wherever it happens, so
                // only the ways through the atomic part count.
                let inside = Context {
                    deep: true,
                    ..cx.clone()
                };
                let limit = std::mem::replace(&mut self.limit, usize::MAX);
                let step = self.entry(inner, way, &inside, depth + 1);
                self.limit = limit;
                paths.open = step.open;
                for end in step.through {
                    let allowed = if cx.deep {
                        end.at <= self.limit
                    } else {
                        end.at == way.at
                    };
                    if allowed {
                        paths.through.push(end);
                    } else {
                        // The parser is past the point where it could back
                        // out, having read a token it may not read.
                        paths.open.push(end.lits);
                    }
                }
            }
            Body::Lookahead(inner) => {
                let inside = Context {
                    deep: true,
                    ..cx.clone()
                };
                let step = self.entry(inner, way, &inside, depth + 1);
                // Looking past what the parser may read counts as reading it.
                paths.open.extend(step.open.iter().cloned());
                let passed = step
                    .open
                    .into_iter()
                    .chain(step.through.into_iter().map(|end| end.lits));
                paths.through.extend(passed.map(|lits| Way {
                    lits,
                    ..way.clone()
                }));
                distinct(&mut paths.through);
            }
            Body::NotFollowedBy(inner) => {
                // The parser goes on where `inner` fails. That can be told of
                // plain tokens behind guards. Otherwise it is taken to go on,
                // which only asks more of the layout.
                let (guards, rest) = guarded(inner);
                let mut end = Sure::Reads(way.at);
                for item in rest {
                    end = match end {
                        Sure::Reads(at) => self.sure(item, at, cx, 0),
                        other => other,
                    };
                }
                match end {
                    Sure::Reads(_) => {
                        // It is followed unless one of the guards fails.
                        let mets: Vec<Met> = guards
                            .iter()
                            .map(|guard| self.met(*guard, way.at, cx))
                            .collect();
                        if mets.iter().any(|met| self.decided(met) == Some(false)) {
                            paths.through.push(way.clone());
                        } else {
                            let open: Vec<Met> = mets
                                .into_iter()
                                .filter(|met| self.decided(met).is_none())
                                .collect();
                            if !open.is_empty() {
                                paths.through.push(Way {
                                    lits: way.lits.with(Lit::Fail(open)),
                                    ..way.clone()
                                });
                            }
                        }
                    }
                    Sure::Refuses | Sure::Breaks | Sure::Unsure => paths.through.push(way.clone()),
                }
            }
            Body::Ref(name) => match self.grammar.parsers.get(name.as_str()) {
                Some(inner) => paths = self.entry(inner, way, cx, depth + 1),
                None => paths.open.push(way.lits.clone()),
            },
            Body::Tok(TokenKind::HygieneInfo) => paths.through.push(way.clone()),
            Body::Sym(_)
            | Body::NonReserved(_)
            | Body::Unicode(..)
            | Body::RawCh(_)
            | Body::Tok(_) => {
                if self.fits(body, way.at) {
                    if !cx.deep
                        || way.at >= self.limit
                        || self.partial(body, way.at)
                        || self.alien(way.at)
                    {
                        // The parser reads a token it may not read, or text
                        // the tree does not show as it would read it.
                        paths.open.push(way.lits.clone());
                    } else {
                        let mut next = Way {
                            at: way.at + 1,
                            ..way.clone()
                        };
                        if matches!(body, Body::RawCh(_)) {
                            // A raw character is read without the whitespace
                            // after it, so what follows must be adjacent.
                            let met = self.met(Guard::NoWs, way.at + 1, cx);
                            if !self.settled(&met) {
                                next.lits = next.lits.with(Lit::Pass(met));
                            }
                        }
                        paths.through.push(next);
                    }
                }
            }
            Body::InterpolatedStr(_) => {
                let lexeme = self.tokens.get(way.at).map(|token| token.lexeme);
                let plain = lexeme == Some(Lexeme::Literal(TokenKind::Str))
                    && self
                        .tokens
                        .get(way.at)
                        .is_some_and(|token| !token.text.contains('{'));
                // A string without holes is one token. One with holes is
                // known only where the parser read it as such.
                let end = if plain {
                    Some(way.at + 1)
                } else {
                    self.strings.get(&way.at).copied()
                };
                match end {
                    Some(end) if cx.deep && end <= self.limit => paths.through.push(Way {
                        at: end,
                        ..way.clone()
                    }),
                    Some(_) => paths.open.push(way.lits.clone()),
                    None => {
                        if matches!(
                            lexeme,
                            Some(Lexeme::Other | Lexeme::Literal(TokenKind::Str))
                        ) {
                            paths.open.push(way.lits.clone());
                        }
                    }
                }
            }
            Body::Cat(category, prec) => {
                if cx.deep {
                    paths = self.called(category, *prec, way, cx, depth);
                } else if self.opening(category, *prec, way.at, cx, depth) != Spine::Refuses {
                    paths.open.push(way.lits.clone());
                }
            }
            Body::CheckPrec(prec) => {
                if cx.prec <= *prec {
                    paths.through.push(way.clone());
                }
            }
            Body::CheckLhsPrec(prec) => {
                if way.lhs >= *prec {
                    paths.through.push(way.clone());
                }
            }
            Body::SetLhsPrec(prec) => paths.through.push(Way {
                lhs: *prec,
                ..way.clone()
            }),
            Body::PushNone | Body::Eps | Body::Check => paths.through.push(way.clone()),
            Body::Fail | Body::Eoi => {}
            Body::Unknown(_) | Body::Raw => paths.open.push(way.lits.clone()),
        }
        paths
    }

    /// The ways through an optional part, or through an item of a list, that
    /// started at token `start`. Where that is an antiquotation and the part
    /// read nothing else, Lean also reads a `?` or a `*` after it, as in
    /// `$x*` and `$xs,*`, which the grammar data leaves out: such a way is
    /// not followed further.
    fn suffixed(&self, start: usize, paths: &mut Paths) {
        if self
            .tokens
            .get(start)
            .is_none_or(|token| token.spliced == super::Spliced::No)
        {
            return;
        }
        let suffix = |at: usize| {
            self.tokens
                .get(at)
                .is_some_and(|token| token.text == "?" || token.text.ends_with('*'))
        };
        let (cut, kept): (Vec<Way>, Vec<Way>) = std::mem::take(&mut paths.through)
            .into_iter()
            .partition(|end| suffix(end.at));
        paths.through = kept;
        paths.open.extend(cut.into_iter().map(|end| end.lits));
    }

    /// The positions that may be saved inside a scope opened at `token`.
    fn scope(&self, kind: Scope, token: usize, cx: &Context) -> Vec<Possible> {
        match kind {
            Scope::Position => vec![Possible::at(token)],
            Scope::NoPosition => vec![Possible::none()],
            Scope::PositionAfterLinebreak => Possible::after_linebreak(cx.anchors.to_vec(), token),
            Scope::Open => cx.anchors.to_vec(),
        }
    }

    /// The way on which `body` fails before it reads a token, if it can.
    fn declined(&mut self, body: &'a Body, way: &Way, cx: &Context, depth: usize) -> Option<Way> {
        match self.refusal(body, way, cx, depth) {
            Refusal::Never => None,
            Refusal::Always => Some(way.clone()),
            Refusal::When(mets) => Some(Way {
                lits: way.lits.with(Lit::Fail(mets)),
                ..way.clone()
            }),
        }
    }

    /// How `body` may fail before it reads a token.
    fn refusal(&mut self, body: &'a Body, way: &Way, cx: &Context, depth: usize) -> Refusal {
        let mut mets = Vec::new();
        match self.spine(body, way.at, way.lhs, cx, &mut mets, depth + 1) {
            Spine::Consumes | Spine::Passes | Spine::Succeeds if mets.is_empty() => Refusal::Never,
            Spine::Consumes | Spine::Passes | Spine::Succeeds => Refusal::When(mets),
            Spine::Refuses | Spine::Backs | Spine::Unknown => Refusal::Always,
        }
    }

    /// What `body` does before it reads the token at `at`. The guards it
    /// meets on the way, whose outcome the layout decides, are added to
    /// `mets`: the answer holds when they all pass, and the parser fails
    /// where it started when one of them does not.
    fn spine(
        &mut self,
        body: &'a Body,
        at: usize,
        lhs: u32,
        cx: &Context,
        mets: &mut Vec<Met>,
        depth: usize,
    ) -> Spine {
        self.spent += 1;
        if depth > 96 || self.spent > self.budget {
            return Spine::Unknown;
        }
        if self.splice == Some(at)
            && matches!(body, Body::Scope(..) | Body::Forbid(..) | Body::Unforbid(_))
        {
            self.splice = None;
            let result = self.spine(body, at, lhs, cx, mets, depth);
            self.splice = Some(at);
            return result;
        }
        match body {
            Body::Guard(guard) => {
                let met = self.met(*guard, at, cx);
                match self.decided(&met) {
                    Some(true) => Spine::Passes,
                    Some(false) => Spine::Refuses,
                    None => {
                        mets.push(met);
                        Spine::Passes
                    }
                }
            }
            Body::Seq(items) => {
                for (index, item) in items.iter().enumerate() {
                    match self.spine(item, at, lhs, cx, mets, depth + 1) {
                        Spine::Passes => {}
                        // What follows may fail, at this token or after it.
                        Spine::Backs | Spine::Succeeds if index + 1 != items.len() => {
                            return Spine::Unknown;
                        }
                        other => return other,
                    }
                }
                Spine::Passes
            }
            Body::Alt(items) => {
                let mut backs = false;
                for (index, item) in items.iter().enumerate() {
                    let mut own = Vec::new();
                    match self.spine(item, at, lhs, cx, &mut own, depth + 1) {
                        Spine::Refuses => {}
                        Spine::Backs => backs = true,
                        Spine::Unknown => return Spine::Unknown,
                        // An alternative before it may have gone on instead.
                        _ if own.is_empty() && backs => return Spine::Succeeds,
                        certain if own.is_empty() => return certain,
                        guarded => {
                            // Its guards decide only if nothing else can go on.
                            if backs {
                                return Spine::Unknown;
                            }
                            for later in &items[index + 1..] {
                                let mut ignored = Vec::new();
                                if self.spine(later, at, lhs, cx, &mut ignored, depth + 1)
                                    != Spine::Refuses
                                {
                                    return Spine::Unknown;
                                }
                            }
                            mets.extend(own);
                            return guarded;
                        }
                    }
                }
                if backs {
                    Spine::Unknown
                } else {
                    Spine::Refuses
                }
            }
            Body::Opt(inner) | Body::Many(inner) => {
                let mut own = Vec::new();
                match self.spine(inner, at, lhs, cx, &mut own, depth + 1) {
                    Spine::Refuses => Spine::Passes,
                    Spine::Consumes if own.is_empty() => Spine::Consumes,
                    _ => Spine::Unknown,
                }
            }
            Body::SepBy { item, nonempty, .. } => {
                let mut own = Vec::new();
                match self.spine(item, at, lhs, cx, &mut own, depth + 1) {
                    Spine::Refuses if !nonempty => Spine::Passes,
                    Spine::Refuses => Spine::Refuses,
                    Spine::Consumes if own.is_empty() || *nonempty => {
                        mets.extend(own);
                        Spine::Consumes
                    }
                    _ => Spine::Unknown,
                }
            }
            Body::Node(kind, _) | Body::Lead(kind, _, _) if documentation(kind).is_some() => {
                if self.alien(at) {
                    Spine::Unknown
                } else if self.documented(kind, at) {
                    Spine::Consumes
                } else {
                    Spine::Refuses
                }
            }
            Body::Many1(inner) | Body::Node(_, inner) => {
                self.spine(inner, at, lhs, cx, mets, depth + 1)
            }
            Body::Lead(_, own, inner) => {
                if cx.prec <= *own {
                    self.spine(inner, at, lhs, cx, mets, depth + 1)
                } else {
                    Spine::Refuses
                }
            }
            Body::Trail(_, own, required, inner) => {
                if cx.prec <= *own && lhs >= *required {
                    self.spine(inner, at, lhs, cx, mets, depth + 1)
                } else {
                    Spine::Refuses
                }
            }
            Body::Forbid(tokens, inner) => {
                let mut forbidden = self.forbidden.last().cloned().unwrap_or_default();
                forbidden.extend(tokens.split(' ').map(str::to_owned));
                self.forbidden.push(forbidden);
                let result = self.spine(inner, at, lhs, cx, mets, depth + 1);
                self.forbidden.pop();
                result
            }
            Body::Unforbid(inner) => {
                self.forbidden.push(Vec::new());
                let result = self.spine(inner, at, lhs, cx, mets, depth + 1);
                self.forbidden.pop();
                result
            }
            // What follows is read with another grammar.
            Body::Scope(Scope::Open, _) => Spine::Unknown,
            Body::Scope(kind, inner) => {
                let inside = Context {
                    anchors: Rc::new(self.scope(*kind, at, cx)),
                    ..cx.clone()
                };
                self.spine(inner, at, lhs, &inside, mets, depth + 1)
            }
            Body::Recover(inner) => {
                // Where the parser inside fails, Lean skips ahead and goes on.
                let mut own = Vec::new();
                match self.spine(inner, at, lhs, cx, &mut own, depth + 1) {
                    Spine::Consumes if own.is_empty() => Spine::Consumes,
                    _ => Spine::Unknown,
                }
            }
            // It passes or fails by the syntax before it, which the walk
            // does not follow.
            Body::Check => Spine::Unknown,
            Body::Atomic(inner) => match self.sure(inner, at, cx, 0) {
                Sure::Reads(end) if end > at => Spine::Consumes,
                Sure::Reads(_) => Spine::Passes,
                Sure::Refuses | Sure::Breaks => Spine::Refuses,
                Sure::Unsure => {
                    let mut own = Vec::new();
                    match self.spine(inner, at, lhs, cx, &mut own, depth + 1) {
                        Spine::Refuses => Spine::Refuses,
                        Spine::Passes => {
                            mets.extend(own);
                            Spine::Passes
                        }
                        // It fails where it started if it fails at all.
                        _ => Spine::Backs,
                    }
                }
            },
            Body::Lookahead(inner) => {
                // It fails where it started only if `inner` fails there.
                let mut ignored = Vec::new();
                if self.spine(inner, at, lhs, cx, &mut ignored, depth + 1) == Spine::Refuses {
                    Spine::Refuses
                } else if matches!(self.sure(inner, at, cx, 0), Sure::Reads(_)) {
                    Spine::Passes
                } else {
                    Spine::Unknown
                }
            }
            Body::NotFollowedBy(inner) => match self.sure(inner, at, cx, 0) {
                Sure::Reads(_) => Spine::Refuses,
                Sure::Refuses | Sure::Breaks => Spine::Passes,
                Sure::Unsure => Spine::Unknown,
            },
            Body::Ref(name) => match self.grammar.parsers.get(name.as_str()) {
                Some(inner) => self.spine(inner, at, lhs, cx, mets, depth + 1),
                None => Spine::Unknown,
            },
            Body::Tok(TokenKind::HygieneInfo)
            | Body::SetLhsPrec(_)
            | Body::PushNone
            | Body::Eps => Spine::Passes,
            Body::Sym(_)
            | Body::NonReserved(_)
            | Body::Unicode(..)
            | Body::RawCh(_)
            | Body::Tok(_) => {
                if self.certain(body, at) {
                    Spine::Consumes
                } else if self.fits(body, at) {
                    Spine::Unknown
                } else {
                    Spine::Refuses
                }
            }
            Body::Cat(category, prec) => self.opening(category, *prec, at, cx, depth),
            Body::CheckPrec(prec) => {
                if cx.prec <= *prec {
                    Spine::Passes
                } else {
                    Spine::Refuses
                }
            }
            Body::CheckLhsPrec(prec) => {
                if lhs >= *prec {
                    Spine::Passes
                } else {
                    Spine::Refuses
                }
            }
            Body::InterpolatedStr(_) => match self.tokens.get(at).map(|token| token.lexeme) {
                Some(Lexeme::Other | Lexeme::Literal(TokenKind::Str)) => Spine::Unknown,
                _ => Spine::Refuses,
            },
            Body::Fail => Spine::Refuses,
            Body::Eoi => {
                if at == self.tokens.len() {
                    Spine::Passes
                } else {
                    Spine::Refuses
                }
            }
            Body::Unknown(_) | Body::Raw => Spine::Unknown,
        }
    }

    /// What a `category` parser does before it reads the token at `at`. It
    /// reads the token if one of its leading parsers is sure to, and fails
    /// where it started if none can.
    fn opening(
        &mut self,
        category: &'a str,
        prec: u32,
        at: usize,
        cx: &Context,
        depth: usize,
    ) -> Spine {
        if self.probing.contains(&(category, prec, at)) {
            return Spine::Unknown;
        }
        let splice = match self.antiquoted(category, at) {
            Some(false) => return Spine::Unknown,
            Some(true) => self.splice.replace(at),
            None => self.splice,
        };
        self.probing.push((category, prec, at));
        let inside = Context { prec, ..cx.clone() };
        let mut result = Spine::Refuses;
        for name in self.members(category, at, true) {
            let Some(body) = self.grammar.parsers.get(name) else {
                continue;
            };
            let mut own = Vec::new();
            match self.spine(body, at, MAX_PREC, &inside, &mut own, depth + 1) {
                Spine::Refuses => {}
                Spine::Consumes if own.is_empty() => {
                    result = Spine::Consumes;
                    break;
                }
                _ => result = Spine::Unknown,
            }
        }
        self.probing.pop();
        self.splice = splice;
        result
    }

    /// What `body` does with the tokens from `at`, when no layout the rules
    /// allow changes it: it is made of plain tokens, and of guards whose
    /// outcome is settled.
    fn sure(&mut self, body: &'a Body, at: usize, cx: &Context, depth: usize) -> Sure {
        if depth > 16 {
            return Sure::Unsure;
        }
        match body {
            Body::Tok(TokenKind::HygieneInfo)
            | Body::SetLhsPrec(_)
            | Body::PushNone
            | Body::Eps => Sure::Reads(at),
            Body::Sym(_) | Body::NonReserved(_) | Body::Unicode(..) | Body::Tok(_) => {
                if self.certain(body, at) {
                    Sure::Reads(at + 1)
                } else if self.fits(body, at) {
                    Sure::Unsure
                } else {
                    Sure::Refuses
                }
            }
            // A raw character is read from the text, whatever token it starts.
            Body::RawCh(text) => match self.tokens.get(at) {
                Some(_) if self.alien(at) => Sure::Unsure,
                Some(token) if token.text == *text => Sure::Reads(at + 1),
                Some(token)
                    if token.text.starts_with(text.as_str()) || token.lexeme == Lexeme::Other =>
                {
                    Sure::Unsure
                }
                _ => Sure::Refuses,
            },
            Body::Guard(guard) => match self.decided(&self.met(*guard, at, cx)) {
                Some(true) => Sure::Reads(at),
                Some(false) => Sure::Refuses,
                None => Sure::Unsure,
            },
            Body::Seq(items) => {
                let (start, mut at, mut open) = (at, at, false);
                for item in items {
                    match self.sure(item, at, cx, depth + 1) {
                        Sure::Reads(end) => at = end,
                        Sure::Refuses if at == start => return Sure::Refuses,
                        // With a guard in front that the layout decides,
                        // the parser fails here or where it started.
                        Sure::Refuses | Sure::Breaks => {
                            return if open { Sure::Unsure } else { Sure::Breaks };
                        }
                        // A guard reads nothing. Whatever the layout makes
                        // of it, what follows may be sure to fail at once.
                        Sure::Unsure if matches!(item, Body::Guard(_)) && at == start => {
                            open = true
                        }
                        Sure::Unsure => return Sure::Unsure,
                    }
                }
                if open { Sure::Unsure } else { Sure::Reads(at) }
            }
            Body::Alt(items) => {
                // The next alternative is tried only after one that failed
                // where it started.
                for item in items {
                    match self.sure(item, at, cx, depth + 1) {
                        Sure::Refuses => {}
                        other => return other,
                    }
                }
                Sure::Refuses
            }
            Body::Opt(inner) => match self.sure(inner, at, cx, depth + 1) {
                Sure::Refuses => Sure::Reads(at),
                other => other,
            },
            Body::Many(inner) => {
                let mut at = at;
                for _ in 0..64 {
                    match self.sure(inner, at, cx, depth + 1) {
                        Sure::Reads(end) if end > at => at = end,
                        Sure::Reads(_) | Sure::Refuses => return Sure::Reads(at),
                        other => return other,
                    }
                }
                Sure::Unsure
            }
            Body::Node(kind, _) | Body::Lead(kind, _, _) if documentation(kind).is_some() => {
                if self.alien(at) {
                    Sure::Unsure
                } else if self.documented(kind, at) {
                    Sure::Reads(at + 1)
                } else {
                    Sure::Refuses
                }
            }
            Body::Node(_, inner) => self.sure(inner, at, cx, depth + 1),
            // A failure inside is taken back to where the parser started.
            Body::Atomic(inner) => match self.sure(inner, at, cx, depth + 1) {
                Sure::Breaks => Sure::Refuses,
                other => other,
            },
            Body::Lead(_, own, inner) => {
                if cx.prec <= *own {
                    self.sure(inner, at, cx, depth + 1)
                } else {
                    Sure::Refuses
                }
            }
            Body::Lookahead(inner) => match self.sure(inner, at, cx, depth + 1) {
                Sure::Reads(_) => Sure::Reads(at),
                other => other,
            },
            Body::NotFollowedBy(inner) => match self.sure(inner, at, cx, depth + 1) {
                Sure::Reads(_) => Sure::Refuses,
                Sure::Refuses | Sure::Breaks => Sure::Reads(at),
                Sure::Unsure => Sure::Unsure,
            },
            Body::CheckPrec(prec) => {
                if cx.prec <= *prec {
                    Sure::Reads(at)
                } else {
                    Sure::Refuses
                }
            }
            Body::Ref(name) => match self.grammar.parsers.get(name.as_str()) {
                Some(inner) => self.sure(inner, at, cx, depth + 1),
                None => Sure::Unsure,
            },
            Body::Fail => Sure::Refuses,
            _ => Sure::Unsure,
        }
    }

    /// Whether `body` reads at most one token and cannot fail after reading
    /// it.
    fn simple(&self, body: &Body, depth: usize) -> bool {
        match body {
            Body::Sym(_) | Body::NonReserved(_) | Body::Unicode(..) | Body::Tok(_) => true,
            Body::Guard(_) | Body::PushNone | Body::Eps => true,
            Body::Alt(items) => items.iter().all(|item| self.simple(item, depth)),
            Body::Seq(items) => {
                // Nothing may follow the token.
                let last = items
                    .iter()
                    .rposition(|item| !matches!(item, Body::PushNone | Body::Eps));
                items.iter().enumerate().all(|(index, item)| match item {
                    Body::Guard(_) | Body::PushNone | Body::Eps => true,
                    Body::Sym(_) | Body::NonReserved(_) | Body::Unicode(..) | Body::Tok(_) => {
                        Some(index) == last
                    }
                    _ => false,
                })
            }
            Body::Ref(name) if depth < 8 => self
                .grammar
                .parsers
                .get(name.as_str())
                .is_some_and(|inner| self.simple(inner, depth + 1)),
            _ => false,
        }
    }

    /// Follows `item (separator item)*` across the tokens ahead. The list
    /// ends where the next item, or the separator, fails before it reads a
    /// token.
    fn repeated(
        &mut self,
        item: &'a Body,
        separator: Option<(&'a Body, bool)>,
        way: &Way,
        cx: &Context,
        depth: usize,
        optional: bool,
    ) -> Paths {
        let mut paths = Paths::default();
        // The ways standing before an item, and whether the list may end there.
        let mut frontier = vec![(way.clone(), optional)];
        while !frontier.is_empty() {
            let mut items = Vec::new();
            for (start, may_end) in &frontier {
                if *may_end {
                    paths.through.extend(self.declined(item, start, cx, depth));
                }
                let mut step = self.entry(item, start, cx, depth + 1);
                self.suffixed(start.at, &mut step);
                paths.open.extend(step.open);
                // An item that reads nothing ends the loop.
                items.extend(step.through.into_iter().filter(|end| end.at > start.at));
            }
            self.spent += items.len();
            distinct(&mut items);
            frontier = Vec::new();
            match separator {
                None => frontier.extend(items.into_iter().map(|end| (end, true))),
                Some((separator, allow_trailing)) => {
                    for end in &items {
                        // The list ends where the separator fails, even
                        // after reading: Lean then takes it back.
                        if self.simple(separator, 0) {
                            paths
                                .through
                                .extend(self.declined(separator, end, cx, depth));
                        } else {
                            paths.through.push(end.clone());
                        }
                        let step = self.entry(separator, end, cx, depth + 1);
                        paths.open.extend(step.open);
                        frontier.extend(
                            step.through
                                .into_iter()
                                .map(|after| (after, allow_trailing)),
                        );
                    }
                }
            }
        }
        distinct(&mut paths.through);
        paths
    }

    /// The ways a `category` parser called at precedence `prec` may read on
    /// from `way`.
    fn called(
        &mut self,
        category: &'a str,
        prec: u32,
        way: &Way,
        cx: &Context,
        depth: usize,
    ) -> Paths {
        let mut paths = Paths::default();
        let Some(token) = self.tokens.get(way.at) else {
            return paths;
        };
        let forbidden = self.forbidden.last().cloned().unwrap_or_default();
        // A forbidden token cannot be read, if it is the token Lean would
        // read here.
        if forbidden.contains(&token.text) && !self.alien(way.at) {
            return paths;
        }
        // The same call on the path the parser took reads the same tokens in
        // every layout the rules allow.
        if let Some((end, lhs)) = self.coincident(category, prec, way.at, &cx.anchors, &forbidden) {
            if end > self.limit {
                paths.open.push(way.lits.clone());
            } else {
                paths.through.push(Way {
                    lits: way.lits.clone(),
                    at: end,
                    lhs,
                });
            }
            return paths;
        }
        let key: Key<'a> = (
            category,
            prec,
            way.at,
            cx.anchors.clone(),
            forbidden,
            self.limit,
        );
        let ends = match self.memo.get(&key) {
            Some(ends) => ends.clone(),
            None => {
                if !self.active.insert(key.clone()) {
                    // The same call is being followed from this token.
                    paths.open.push(way.lits.clone());
                    return paths;
                }
                let ends = Rc::new(self.simulate(category, prec, way.at, cx, depth));
                self.active.remove(&key);
                self.memo.insert(key, ends.clone());
                ends
            }
        };
        paths
            .open
            .extend(ends.open.iter().map(|lits| way.lits.append(lits)));
        paths
            .through
            .extend(ends.through.iter().map(|(at, lhs, lits)| Way {
                lits: way.lits.append(lits),
                at: *at,
                lhs: *lhs,
            }));
        paths
    }

    /// Follows a `category` parser from the token at `at`: each leading
    /// parser the token can start, then the trailing parsers for as long as
    /// one can go on. The loop ends where every trailing parser fails before
    /// it reads a token.
    fn simulate(
        &mut self,
        category: &'a str,
        prec: u32,
        at: usize,
        cx: &Context,
        depth: usize,
    ) -> Ends {
        let inside = Context {
            anchors: cx.anchors.clone(),
            prec,
            deep: true,
        };
        let start = Way {
            lits: Lits::default(),
            at,
            lhs: MAX_PREC,
        };
        let mut ends = Ends::default();
        let mut frontier = Vec::new();
        // At the `$` of an antiquotation, the leading parsers read it as
        // the grammar data says, if Lean is known to do no more there.
        let splice = match self.antiquoted(category, at) {
            Some(false) => {
                ends.open.push(Vec::new());
                return ends;
            }
            Some(true) => self.splice.replace(at),
            None => self.splice,
        };
        for name in self.members(category, at, true) {
            let Some(body) = self.grammar.parsers.get(name) else {
                continue;
            };
            let step = self.entry(body, &start, &inside, depth + 1);
            ends.open.extend(step.open.iter().map(Lits::list));
            frontier.extend(step.through.into_iter().filter(|end| end.at > at));
        }
        self.splice = splice;
        // The ways seen at each token after a node, and what they all
        // assume. Past `WIDTH` they are followed on as one way that assumes
        // only that (see `distinct`).
        let mut seen = HashSet::new();
        let mut crowd: HashMap<(usize, u32), (usize, Vec<Lit>)> = HashMap::new();
        while let Some(mut way) = frontier.pop() {
            let list = way.lits.list();
            if !seen.insert((way.at, way.lhs, list.clone())) {
                continue;
            }
            self.spent += 1;
            let (count, shared) = crowd
                .entry((way.at, way.lhs))
                .or_insert_with(|| (0, list.clone()));
            *count += 1;
            let before = shared.len();
            shared.retain(|lit| list.contains(lit));
            if *count > WIDTH {
                if *count > WIDTH + 1 && shared.len() == before {
                    // The way that stands for it has been followed.
                    continue;
                }
                way.lits = Lits::default().append(shared);
            }
            let mut stop = Some(way.clone());
            for name in self.members(category, way.at, false) {
                let Some(body) = self.grammar.parsers.get(name) else {
                    continue;
                };
                let step = self.entry(body, &way, &inside, depth + 1);
                ends.open.extend(step.open.iter().map(Lits::list));
                frontier.extend(step.through.into_iter().filter(|end| end.at > way.at));
                if let Some(current) = stop.take() {
                    stop = self.declined(body, &current, &inside, depth);
                }
            }
            if let Some(stop) = stop {
                ends.through.push((stop.at, stop.lhs, stop.lits.list()));
            }
        }
        ends
    }

    fn exclude_all(&mut self, ways: Vec<Lits>, what: &str) {
        let mut seen = HashSet::new();
        let mut lists: Vec<Vec<Lit>> = ways
            .iter()
            .map(Lits::list)
            .filter(|list| seen.insert(list.clone()))
            .collect();
        if lists.len() > BREADTH {
            // Too many to rule out one by one. The ways whose last
            // assumption is the same are ruled out together, by ruling out
            // what they all assume.
            let mut groups: Vec<(Option<Lit>, Vec<Vec<Lit>>)> = Vec::new();
            for list in lists {
                let last = list.last().cloned();
                match groups.iter_mut().find(|(key, _)| *key == last) {
                    Some((_, group)) => group.push(list),
                    None => groups.push((last, vec![list])),
                }
            }
            lists = groups
                .into_iter()
                .map(|(_, group)| common(group.into_iter()))
                .collect();
        }
        for list in lists {
            self.exclude(&list, what);
        }
    }

    /// The parser did not continue with `body` here. If the next tokens could
    /// start it, the guards in front must keep failing. With `through`, Lean
    /// takes back whatever `body` reads when it fails, as it does for a
    /// separator and inside `notFollowedBy`: `body` is then followed to its
    /// end, and it is getting there that would have changed the tree, even
    /// without reading anything.
    ///
    /// Lean ran `body` here and it failed before reading a token. If the
    /// analysis holds that it cannot, the analysis is wrong about this
    /// parser, and no layout is allowed.
    pub(super) fn stopped(&mut self, body: &'a Body, what: &str, through: bool) {
        let start = Way {
            lits: Lits::default(),
            at: self.cursor,
            lhs: self.left,
        };
        let cx = self.context(through);
        if !self.memo.is_empty() {
            self.memo.clear();
        }
        if !through && matches!(self.refusal(body, &start, &cx, 0), Refusal::Never) {
            self.inexplicable(&format!(
                "{} (not {what}): the grammar does not show what stopped it",
                self.origin()
            ));
        }
        let paths = self.entry(body, &start, &cx, 0);
        let mut ways = paths.open;
        if through {
            ways.extend(paths.through.into_iter().map(|end| end.lits));
        }
        self.exclude_all(ways, what);
    }

    /// The alternative taken read an antiquotation from token `start`, and
    /// nothing else. Lean then runs the alternatives after it too, and keeps
    /// what one of them reads if that is more. They are not followed past
    /// the `$`, which a parser of any kind may read, so `body` must fail
    /// before it.
    pub(super) fn outlasted(&mut self, body: &'a Body, start: usize) {
        let way = Way {
            lits: Lits::default(),
            at: start,
            lhs: MAX_PREC,
        };
        let cx = self.context(false);
        if !self.memo.is_empty() {
            self.memo.clear();
        }
        let paths = self.entry(body, &way, &cx, 0);
        self.exclude_all(paths.open, "an alternative after an antiquotation");
    }

    /// Lean ran `body` from the cursor in a longest match, and another parser
    /// won by reading up to token `end`. `body` is followed across the tokens
    /// ahead, through the category parsers it calls. It would change the
    /// result by reading token `end`, since even failing after that beats
    /// the winner. With `ties`, its priority is not below the winner's, and
    /// it would also change the result by ending at `end`. No layout may meet
    /// what such a way assumes.
    pub(super) fn outdone(
        &mut self,
        body: &'a Body,
        what: &str,
        end: usize,
        prec: u32,
        lhs: u32,
        ties: bool,
    ) {
        let start = Way {
            lits: Lits::default(),
            at: self.cursor,
            lhs,
        };
        let cx = Context {
            anchors: Rc::new(self.anchors()),
            prec,
            deep: true,
        };
        self.limit = end;
        let paths = self.entry(body, &start, &cx, 0);
        self.limit = usize::MAX;
        let mut ways = paths.open;
        if ties {
            ways.extend(
                paths
                    .through
                    .into_iter()
                    .filter(|way| way.at >= end)
                    .map(|way| way.lits),
            );
        }
        self.exclude_all(ways, what);
    }

    /// Whether `body` is sure to read the tokens at the cursor, or sure not
    /// to, when the tokens alone decide.
    pub(super) fn reads(&mut self, body: &'a Body) -> Option<bool> {
        let cx = self.context(true);
        match self.sure(body, self.cursor, &cx, 0) {
            Sure::Reads(_) => Some(true),
            Sure::Refuses | Sure::Breaks => Some(false),
            Sure::Unsure => None,
        }
    }

    /// What each way through `body` from the cursor assumes, when the parser
    /// can back out.
    pub(super) fn ahead(&mut self, body: &'a Body) -> Vec<Vec<Lit>> {
        let start = Way {
            lits: Lits::default(),
            at: self.cursor,
            lhs: self.left,
        };
        let cx = self.context(true);
        if !self.memo.is_empty() {
            self.memo.clear();
        }
        let paths = self.entry(body, &start, &cx, 0);
        paths
            .open
            .iter()
            .chain(paths.through.iter().map(|end| &end.lits))
            .map(Lits::list)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn passes(token: usize) -> Lit {
        Lit::Pass(Met {
            guard: Guard::ColGt,
            token,
            anchors: Rc::new(vec![Possible::at(0)]),
        })
    }

    /// Past `WIDTH` ways at one token, a single way stands for them all. It
    /// assumes only what each of them assumes, so the rule it leads to asks
    /// for no less than theirs would.
    #[test]
    fn many_ways_at_one_token_are_followed_as_one() {
        let way = |at: usize, own: usize| Way {
            lits: Lits::default().append(&[passes(1), passes(own)]),
            at,
            lhs: MAX_PREC,
        };
        let mut ways: Vec<Way> = (0..=WIDTH).map(|index| way(7, 10 + index)).collect();
        // A way elsewhere is kept as it is, once.
        ways.extend([way(8, 30), way(8, 30)]);
        distinct(&mut ways);
        let found: Vec<(usize, Vec<Lit>)> =
            ways.iter().map(|way| (way.at, way.lits.list())).collect();
        assert_eq!(
            found,
            vec![(7, vec![passes(1)]), (8, vec![passes(1), passes(30)])]
        );
        // Up to `WIDTH`, each is followed on its own.
        let mut ways: Vec<Way> = (0..WIDTH).map(|index| way(7, 10 + index)).collect();
        distinct(&mut ways);
        assert_eq!(ways.len(), WIDTH);
    }
}
