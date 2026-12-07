//! Derives the layout rules of a parsed module from Lean's grammar.
//!
//! Each syntax node is aligned with the skeleton of the parser that produced
//! it. Every guard met on the way becomes a clause that all candidate layouts
//! must satisfy. Where the parser stopped (an optional part left out, a
//! repetition ended, an earlier alternative not taken, no trailing parser
//! applied) and the next token could have continued, the guards that stopped
//! it must keep failing. Where Lean ran several parsers and kept the one that
//! read furthest, the same holds for the guards of those that lost.

use crate::ext::Extensions;
use crate::frontend::Syntax;
use crate::grammar::{Behavior, Body, Grammar, Member, Scope, TokenKind};
use crate::layout_core::{Atom, Guard};
use crate::source::{Item, Reading};
use crate::{Error, ErrorKind, Result};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

const MAX_PREC: u32 = 1024;

/// How many steps the analysis may spend following the parsers that the
/// tree did not take: this many for each token of the module, and a little
/// to start with. The corpora stay well within it. A module that needs more
/// is refused, which keeps time and memory in proportion to its size
/// whatever it contains.
const BUDGET_PER_TOKEN: usize = 500;
const BUDGET_BASE: usize = 500_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Lexeme {
    Atom,
    Ident,
    Literal(TokenKind),
    Other,
}

/// Whether a token is the `$` of an antiquotation, and of which kind. Lean
/// lets many parsers read an antiquotation in place of what they normally
/// read, and the grammar data leaves that out, except for the antiquotation
/// parser of each category.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Spliced {
    No,
    /// `$x`: the antiquotation parser of any category reads it.
    Any,
    /// `$x:cat`: only the antiquotation parser of that category does.
    Only(String),
    /// An antiquotation of another form.
    Other,
}

struct Token {
    text: String,
    lexeme: Lexeme,
    spliced: Spliced,
}

/// Whether the node is a documentation comment whose text Lean read as one
/// atom. It is then one token here too. With the option `doc.verso` set,
/// Lean reads the text as markup instead, relative to the column where the
/// comment opens: such a comment is left to the grammar data, which does not
/// describe the markup, so that no rules are derived for it.
fn is_documentation(stx: &Syntax) -> bool {
    let (Syntax::Node { children, .. }, true) = (
        stx,
        stx.is("Lean.Parser.Command.docComment") || stx.is("Lean.Parser.Command.moduleDoc"),
    ) else {
        return false;
    };
    matches!(children.as_slice(), [Syntax::Atom(_), body] if body.is("Lean.Parser.Command.commentBody"))
}

/// What the `$` at the start of a node of this kind is. The node of an
/// antiquotation holds the `$`, any more that escape it, what is spliced,
/// and its name if it has one.
fn antiquotation(kind: &str, children: &[Syntax]) -> Spliced {
    let category = kind.strip_suffix(".pseudo.antiquot");
    let escaped = children
        .get(1)
        .and_then(null)
        .is_none_or(|escapes| !escapes.is_empty());
    match category {
        Some(_) if escaped => Spliced::Other,
        Some(category) if children.get(3).is_some_and(|name| name.is("antiquotName")) => {
            Spliced::Only(category.to_owned())
        }
        Some(_) => Spliced::Any,
        None if kind.ends_with(".antiquot")
            || kind.ends_with(".antiquot_scope")
            || kind == "token_antiquot" =>
        {
            Spliced::Other
        }
        None => Spliced::No,
    }
}

/// The delimiter that opens a documentation comment of this syntax kind.
fn documentation(kind: &str) -> Option<&'static str> {
    match kind {
        "Lean.Parser.Command.docComment" => Some("/--"),
        "Lean.Parser.Command.moduleDoc" => Some("/-!"),
        _ => None,
    }
}

fn literal(kind: &str) -> Option<TokenKind> {
    Some(match kind {
        "num" => TokenKind::Num,
        "str" => TokenKind::Str,
        "char" => TokenKind::Char,
        "name" => TokenKind::Name,
        "scientific" => TokenKind::Scientific,
        "fieldIdx" => TokenKind::FieldIdx,
        "hexnum" => TokenKind::Hexnum,
        _ => return None,
    })
}

/// The source tokens in order, counted exactly as the frontend decoder does.
/// A `$` found directly in `stx` is marked with `spliced`.
fn collect(
    stx: &Syntax,
    lexeme: Lexeme,
    spliced: &Spliced,
    extensions: &Extensions,
    tokens: &mut Vec<Token>,
) {
    match stx {
        Syntax::Missing => {}
        Syntax::Atom(text) => {
            if !text.is_empty() {
                let spliced = if text == "$" {
                    spliced.clone()
                } else {
                    Spliced::No
                };
                tokens.push(Token {
                    text: text.clone(),
                    lexeme,
                    spliced,
                });
            }
        }
        Syntax::Ident { raw, .. } => {
            if !raw.is_empty() {
                tokens.push(Token {
                    text: raw.clone(),
                    lexeme: Lexeme::Ident,
                    spliced: Spliced::No,
                });
            }
        }
        Syntax::Node { kind, children } => {
            if is_documentation(stx) {
                // One token, which only a documentation parser can start.
                let open = match children.first() {
                    Some(Syntax::Atom(open)) => open.clone(),
                    _ => String::new(),
                };
                tokens.push(Token {
                    text: open,
                    lexeme: Lexeme::Atom,
                    spliced: Spliced::No,
                });
            } else if let Some(open) = extensions.opaque_token(stx) {
                tokens.push(Token {
                    text: open.to_owned(),
                    lexeme: Lexeme::Atom,
                    spliced: Spliced::No,
                });
            } else if kind.is("choice") {
                if let Some(first) = children.first() {
                    collect(first, Lexeme::Atom, &Spliced::No, extensions, tokens);
                }
            } else {
                let name = kind.to_string();
                let inner = match literal(&name) {
                    Some(kind) => Lexeme::Literal(kind),
                    None if kind.is("interpolatedStrKind") => Lexeme::Other,
                    None => Lexeme::Atom,
                };
                // The `$` of an antiquotation is its first child, and any more
                // that escape it are in the list that follows.
                let own = if kind.is("null") {
                    spliced.clone()
                } else {
                    antiquotation(&name, children)
                };
                for (index, child) in children.iter().enumerate() {
                    let atom = matches!(child, Syntax::Atom(_));
                    let mark = if own == Spliced::No {
                        &Spliced::No
                    } else if atom && (index == 0 || kind.is("null")) {
                        &own
                    } else if atom || (index == 1 && null(child).is_some()) {
                        &Spliced::Other
                    } else {
                        &Spliced::No
                    };
                    collect(child, inner, mark, extensions, tokens);
                }
            }
        }
    }
}

fn count(stx: &Syntax, extensions: &Extensions) -> usize {
    let mut tokens = Vec::new();
    collect(stx, Lexeme::Atom, &Spliced::No, extensions, &mut tokens);
    tokens.len()
}

/// Visits every extension-owned opaque node in token order, returning
/// `(token_index, node)` pairs matching [`collect`].
pub(crate) fn opaque_nodes<'a>(
    tree: &'a Syntax,
    extensions: &Extensions,
) -> Vec<(usize, &'a Syntax)> {
    fn walk<'a>(
        stx: &'a Syntax,
        extensions: &Extensions,
        cursor: &mut usize,
        out: &mut Vec<(usize, &'a Syntax)>,
    ) {
        match stx {
            Syntax::Missing => {}
            Syntax::Atom(text) => {
                if !text.is_empty() {
                    *cursor += 1;
                }
            }
            Syntax::Ident { raw, .. } => {
                if !raw.is_empty() {
                    *cursor += 1;
                }
            }
            Syntax::Node { kind, children } => {
                if is_documentation(stx) {
                    *cursor += 1;
                } else if extensions.opaque_token(stx).is_some() {
                    out.push((*cursor, stx));
                    *cursor += 1;
                } else if kind.is("choice") {
                    if let Some(first) = children.first() {
                        walk(first, extensions, cursor, out);
                    }
                } else {
                    for child in children {
                        walk(child, extensions, cursor, out);
                    }
                }
            }
        }
    }
    let mut cursor = 0;
    let mut out = Vec::new();
    walk(tree, extensions, &mut cursor, &mut out);
    out
}

/// What Lean's tokenizer reads at a token, as far as the lookup of category
/// parsers goes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Peek {
    /// Nothing that a parser can read.
    Nothing,
    /// A symbol of the token table.
    Symbol,
    /// An identifier.
    Ident,
    /// A literal of one of these kinds.
    Kinds(&'static [&'static str]),
    /// Text that the token table does not decide.
    Unknown,
}

#[derive(Clone, Debug)]
pub(crate) struct Clause {
    pub(crate) atoms: Vec<Atom>,
    /// The parser the clause comes from, for diagnostics.
    pub(crate) origin: String,
    /// Whether every accepted layout of the module must satisfy this clause
    /// (as opposed to a conservative over-approximation).
    pub(crate) necessary: bool,
}

/// A guard as the parser meets it: evaluated before token `token`, against
/// the position saved at token `anchor`. Tokens are numbered in source order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Check {
    guard: Guard,
    token: usize,
    anchor: Option<usize>,
    expect: bool,
    after_break: bool,
}

fn positional(guard: Guard) -> bool {
    matches!(
        guard,
        Guard::ColGt | Guard::ColGe | Guard::ColEq | Guard::LineEq
    )
}

fn code(guard: Guard) -> u8 {
    match guard {
        Guard::Ws => 0,
        Guard::NoWs => 1,
        Guard::Linebreak => 2,
        Guard::ColGt => 3,
        Guard::ColGe => 4,
        Guard::ColEq => 5,
        Guard::LineEq => 6,
        Guard::ColIs => 7,
    }
}

impl std::hash::Hash for Check {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (
            code(self.guard),
            self.token,
            self.anchor,
            self.expect,
            self.after_break,
        )
            .hash(state);
    }
}

impl Check {
    /// The check in terms of items, where `items[token]` is the item holding
    /// a token and the last entry is the end of the file. The flag is `true`
    /// when the atom is exact (not strengthened across a comment).
    fn atom(&self, items: &[usize]) -> Option<(Atom, bool)> {
        let token = *items.get(self.token)?;
        let mut exact = true;
        let (anchor, after_break) = if positional(self.guard) {
            match self.anchor {
                None => (None, false),
                Some(anchor) => {
                    let item = *items.get(anchor)?;
                    // Lean looks for the line break in everything since the
                    // previous token. With a comment in between, the atom
                    // speaks of every layout instead, which asks for more.
                    let adjacent = anchor != 0 && items[anchor - 1] + 1 == item;
                    if self.after_break && !adjacent {
                        exact = false;
                    }
                    (Some(item), self.after_break && adjacent)
                }
            }
        } else {
            // The gap a guard looks at starts after the previous token.
            match self.token.checked_sub(1) {
                None => (None, false),
                Some(previous) => (Some(*items.get(previous)?), false),
            }
        };
        Some((
            Atom {
                guard: self.guard,
                token,
                anchor,
                expect: self.expect,
                after_break,
            },
            exact,
        ))
    }
}

struct Rule {
    checks: Vec<Check>,
    origin: String,
    necessary: bool,
}

struct Snapshot {
    cursor: usize,
    clauses: usize,
    scopes: Vec<Vec<Possible>>,
    origins: usize,
    forbidden: Vec<Vec<String>>,
    calls: usize,
}

/// A category parser call on the path the parser took: where it started,
/// what it was called with, and where it ended.
struct Call<'a> {
    at: usize,
    category: &'a str,
    prec: u32,
    anchors: Vec<Possible>,
    forbidden: Vec<String>,
    /// The parsing context it was made in.
    context: usize,
    end: usize,
    /// The precedence of the node it produced, as `checkLhsPrec` sees it.
    lhs: u32,
}

type Next<'c, 'a, 't> = &'c mut dyn FnMut(&mut Engine<'a, 't>, usize) -> bool;

type Extras = Rc<Vec<String>>;

struct Engine<'a, 't> {
    grammar: &'a Grammar,
    extensions: &'t Extensions,
    items: &'t [Item],
    token_items: &'t [usize],
    pinned_columns: &'t [(usize, usize)],
    /// The grammars Lean read the module with, and the one in force for the
    /// parser being analysed.
    reading: &'t Reading,
    current: usize,
    /// The grammar Lean read each token with.
    zone: Vec<usize>,
    /// The syntax after each `open … in`, by its first token: where it ends,
    /// and its grammar. Then the ones the walk has been through.
    zones: HashMap<usize, (usize, usize)>,
    entered: HashSet<usize>,
    /// The parsing context of the parser being analysed: its grammar and the
    /// namespaces open in it. Each command has its own, and so has the syntax
    /// after each `open … in`.
    context: usize,
    contexts: usize,
    /// The `$` at which the antiquotation parser of a category is being
    /// followed, which reads it as the grammar data says.
    splice: Option<usize>,
    /// The tokens that whitespace precedes in every layout the rules allow,
    /// whatever the parsers do: those after a `$` that starts no
    /// antiquotation.
    spaced: HashSet<usize>,
    /// Every member of every category the grammar data describes.
    known: HashSet<(&'a str, &'a str)>,
    /// For each grammar looked at, what it holds that the data does not
    /// describe.
    strangers: Vec<Option<Option<String>>>,
    /// The tokens one grammar's table has and another's has not.
    extras: RefCell<HashMap<(usize, usize), Extras>>,
    tokens: Vec<Token>,
    cursor: usize,
    /// Possible saved positions, innermost last. Each entry lists the
    /// positions the scope may have saved.
    scopes: Vec<Vec<Possible>>,
    clauses: Vec<Rule>,
    origins: Vec<&'a str>,
    /// The syntax categories being parsed, innermost last.
    categories: Vec<&'a str>,
    /// The precedences the category parsers being matched were called with,
    /// innermost last.
    precs: Vec<u32>,
    /// The precedence of the category node matched last.
    left: u32,
    /// The kinds of the nodes Lean kept together with the trailing node
    /// about to be matched.
    tied: Vec<String>,
    /// Tokens no parser may consume here (`withForbidden`), innermost last.
    forbidden: Vec<Vec<String>>,
    kinds: HashMap<(&'a str, String), Vec<&'a str>>,
    /// The leading parsers of a category that Lean runs at a given token,
    /// under a given grammar.
    leaders: HashMap<(usize, &'a str, Lexeme, String), Vec<&'a str>>,
    /// The trailing parsers of a category that Lean runs at a given token.
    followers: HashMap<(usize, &'a str, Lexeme, String), Vec<&'a str>>,
    /// The category calls matched so far, and those starting at each token.
    calls: Vec<Call<'a>>,
    called: HashMap<usize, Vec<usize>>,
    /// Where the interpolated string starting at a token ends.
    strings: HashMap<usize, usize>,
    /// While following a parser that lost a longest match: the token after
    /// the last one the winner read. Reading it would have won.
    limit: usize,
    /// While following a parser that lost a longest match: the guards the
    /// winner needs, which therefore pass in every layout the rules allow,
    /// and the guards that kept the winner from reading on, which fail in
    /// every such layout.
    settled: HashSet<Check>,
    refuted: HashSet<Check>,
    /// What the category calls followed from one place can read.
    memo: HashMap<continuation::Key<'a>, Rc<continuation::Ends>>,
    active: HashSet<continuation::Key<'a>>,
    /// The category calls whose first token is being looked at.
    probing: Vec<(&'a str, u32, usize)>,
    /// The position saved when none is.
    unanchored: Rc<Vec<Possible>>,
    spent: usize,
    budget: usize,
    /// What kept the furthest attempt to match the tree from going on, and
    /// the token it had reached.
    failure: Option<(usize, String)>,
    steps: usize,
    tree: std::marker::PhantomData<&'t Syntax>,
}

fn unsupported(message: impl Into<String>) -> Error {
    Error::new(ErrorKind::Unsupported, message)
}

fn top(body: &Body) -> &Body {
    match body {
        Body::Scope(_, inner)
        | Body::Atomic(inner)
        | Body::Unforbid(inner)
        | Body::Forbid(_, inner) => top(inner),
        other => other,
    }
}

/// The precedence at which a category member parses, if it declares one.
fn precedence(body: &Body) -> Option<u32> {
    match top(body) {
        Body::Lead(_, prec, _) | Body::Trail(_, prec, _, _) => Some(*prec),
        Body::Seq(items) => items.iter().find_map(|item| match item {
            Body::CheckPrec(prec) => Some(*prec),
            _ => None,
        }),
        _ => None,
    }
}

impl<'a, 't> Engine<'a, 't> {
    fn snapshot(&self) -> Snapshot {
        Snapshot {
            cursor: self.cursor,
            clauses: self.clauses.len(),
            scopes: self.scopes.clone(),
            origins: self.origins.len(),
            forbidden: self.forbidden.clone(),
            calls: self.calls.len(),
        }
    }

    fn restore(&mut self, snapshot: Snapshot) {
        self.cursor = snapshot.cursor;
        self.clauses.truncate(snapshot.clauses);
        self.scopes = snapshot.scopes;
        self.origins.truncate(snapshot.origins);
        self.forbidden = snapshot.forbidden;
        self.calls.truncate(snapshot.calls);
    }

    fn fail(&mut self, message: String) -> bool {
        if self
            .failure
            .as_ref()
            .is_none_or(|(reached, _)| *reached < self.cursor)
        {
            self.failure = Some((self.cursor, message));
        }
        false
    }

    fn origin(&self) -> String {
        self.origins.last().copied().unwrap_or("module").to_owned()
    }

    fn anchors(&self) -> Vec<Possible> {
        self.scopes
            .last()
            .cloned()
            .unwrap_or_else(|| vec![Possible::none()])
    }

    /// A guard on the path the parser took: it must pass, whichever of the
    /// possible positions is saved.
    fn require(&mut self, guard: Guard) {
        let origin = self.origin();
        let anchors = if positional(guard) {
            self.anchors()
        } else {
            vec![Possible::none()]
        };
        let necessary = anchors.len() == 1;
        for possible in anchors {
            let checks = vec![possible.check(guard, self.cursor, true)];
            self.clauses.push(Rule {
                checks,
                origin: origin.clone(),
                necessary,
            });
        }
    }

    /// Lean did something here that the analysis does not account for.
    /// Nothing then says which layouts are safe: the rule added has no atom,
    /// and no layout satisfies it.
    fn inexplicable(&mut self, what: &str) {
        let ahead: Vec<&str> = self
            .tokens
            .iter()
            .skip(self.cursor)
            .take(8)
            .map(|token| token.text.as_str())
            .collect();
        self.clauses.push(Rule {
            checks: Vec::new(),
            origin: format!("{what}, at `{}`", ahead.join(" ")),
            necessary: false,
        });
    }

    /// A way for a parser to change the result: no layout may meet all it
    /// assumes. Whichever of the possible positions is saved, a guard it
    /// needs to pass must fail, or all the guards of a group it needs to
    /// fail must pass.
    ///
    /// A way that assumes nothing would change the result in every layout,
    /// the input's included. Lean did not take it, so the analysis lacks the
    /// reason.
    fn exclude(&mut self, lits: &[continuation::Lit], what: &str) {
        use continuation::Lit;
        let origin = format!("{} (not {what})", self.origin());
        if lits.is_empty() {
            self.inexplicable(&format!(
                "{origin}: the grammar does not show what keeps it from reading on"
            ));
            return;
        }
        let mut variants: Vec<Vec<Check>> = vec![Vec::new()];
        for lit in lits {
            let choices: Vec<Check> = match lit {
                Lit::Pass(met) => met
                    .anchors
                    .iter()
                    .map(|possible| possible.check(met.guard, met.token, false))
                    .collect(),
                Lit::Fail(mets) => mets
                    .iter()
                    .flat_map(|met| {
                        met.anchors
                            .iter()
                            .map(|possible| possible.check(met.guard, met.token, true))
                    })
                    .collect(),
            };
            if matches!(lit, Lit::Fail(_)) && variants.len() * choices.len() > 16 {
                // Too many rules: leaving the group out asks for more.
                continue;
            }
            variants = variants
                .iter()
                .flat_map(|variant| {
                    choices.iter().map(|choice| {
                        let mut checks = variant.clone();
                        if !checks.contains(choice) {
                            checks.push(*choice);
                        }
                        checks
                    })
                })
                .collect();
        }
        // The walk may find ways the parser cannot take, so Lean may read a
        // layout that meets all a way assumes as the input all the same: the
        // rule is not known to be necessary.
        for checks in variants {
            self.clauses.push(Rule {
                checks,
                origin: origin.clone(),
                necessary: false,
            });
        }
    }

    /// The category call just matched read the tokens from `start` to the
    /// cursor.
    fn record(&mut self, category: &'a str, prec: u32, start: usize) {
        let index = self.calls.len();
        self.calls.push(Call {
            at: start,
            category,
            prec,
            anchors: self.anchors(),
            forbidden: self.forbidden.last().cloned().unwrap_or_default(),
            context: self.context,
            end: self.cursor,
            lhs: self.left,
        });
        self.called.entry(start).or_default().push(index);
    }

    /// Where the same category call on the path the parser took ended, and
    /// the precedence it left. It is the same call only in the same parsing
    /// context.
    fn coincident(
        &self,
        category: &str,
        prec: u32,
        at: usize,
        anchors: &[Possible],
        forbidden: &[String],
    ) -> Option<(usize, u32)> {
        self.called.get(&at)?.iter().rev().find_map(|&index| {
            let call = self.calls.get(index)?;
            (call.at == at
                && call.category == category
                && call.prec == prec
                && call.anchors == anchors
                && call.forbidden == forbidden
                && call.context == self.context)
                .then_some((call.end, call.lhs))
        })
    }

    fn parser(&mut self, name: &str) -> Option<&'a Body> {
        let body = self.grammar.parsers.get(name);
        if body.is_none() {
            self.fail(format!("no grammar skeleton for parser {name}"));
        }
        body
    }

    /// Whether the grammar data describes all of grammar `index`. Syntax it
    /// does not describe could read anything under any layout, and a token it
    /// does not list could change how the text around it is read.
    fn admit(&mut self, index: usize) -> bool {
        if self.strangers[index].is_none() {
            let available = &self.reading.grammars[index];
            let member = available.members.iter().find_map(|(category, members)| {
                members
                    .iter()
                    .find(|member| !self.known.contains(&(category.as_str(), member.as_str())))
                    .map(|member| format!("the {category} syntax {member}"))
            });
            let token = || {
                let unknown = available
                    .tokens
                    .iter()
                    .find(|token| !self.grammar.tokens.contains(*token));
                unknown.map(|token| format!("the token `{token}`"))
            };
            self.strangers[index] = Some(member.or_else(token));
        }
        match &self.strangers[index] {
            Some(Some(stranger)) => {
                let message =
                    format!("{stranger} is in force, and the grammar data does not describe it");
                self.fail(message)
            }
            _ => true,
        }
    }

    /// Whether the text is a token of the grammar in force.
    fn reserved(&self, text: &str) -> bool {
        match self.reading.grammars.get(self.current) {
            Some(available) => available.tokens.contains(text),
            None => self.grammar.tokens.contains(text),
        }
    }

    /// Whether the grammar in force has this member of `category`.
    fn has(&self, category: &str, member: &str) -> bool {
        // Every category reads an antiquotation, which has no declaration.
        member.ends_with(".pseudo.antiquot")
            || match self.reading.grammars.get(self.current) {
                Some(available) => available
                    .members
                    .get(category)
                    .is_some_and(|members| members.contains(member)),
                None => true,
            }
    }

    /// Whether `text` is a single unescaped identifier word (`isIdFirst`
    /// followed by `isIdRest*`). Such a token, when absent from `here.tokens`
    /// and not a prefix of any longer symbol in `here.tokens`, is read by
    /// Lean's tokenizer in `here` as an identifier of the exact same text.
    fn plain_ident(&self, text: &str) -> bool {
        let mut chars = text.chars();
        chars.next().is_some_and(|c| self.grammar.id_first(c))
            && chars.all(|c| self.grammar.id_rest(c))
    }

    /// Whether the grammar in force may read the text at token `index` as
    /// another token than the tree has there, or a parser may read it in a
    /// way the grammar data does not show.
    ///
    /// Lean read the token with the grammar of its place, which is another
    /// after a command that opens a namespace and inside an `open … in`. A
    /// larger token table can make a longer symbol of the text, or a keyword
    /// of an identifier, and a smaller one may lack the symbol. A literal is
    /// read without the table.
    ///
    /// The `$` of an antiquotation is read by parsers of every kind, in
    /// place of what they normally read. Only where a category parser starts
    /// at it is what Lean does known (`spliced`).
    fn alien(&self, index: usize) -> bool {
        let (Some(token), Some(&zone)) = (self.tokens.get(index), self.zone.get(index)) else {
            return false;
        };
        if token.spliced != Spliced::No && self.splice != Some(index) {
            return true;
        }
        if zone == self.current || !matches!(token.lexeme, Lexeme::Atom | Lexeme::Ident) {
            return false;
        }
        let grammars = &self.reading.grammars;
        let (Some(here), Some(there)) = (grammars.get(self.current), grammars.get(zone)) else {
            return true;
        };
        if there.tokens.contains(&token.text)
            && !here.tokens.contains(&token.text)
            && !self.plain_ident(&token.text)
        {
            return true;
        }
        let extras = self
            .extras
            .borrow_mut()
            .entry((self.current, zone))
            .or_insert_with(|| Rc::new(here.tokens.difference(&there.tokens).cloned().collect()))
            .clone();
        extras.iter().any(|extra| extra.starts_with(&token.text))
    }

    /// Whether a `category` parser called at token `at` can be followed
    /// there, when that is the `$` of an antiquotation: `None` if it is not.
    ///
    /// Lean first tries the antiquotation parser of the category
    /// (`leadingParser`). It reads `$x` whatever the category, and `$x:cat`
    /// for its own. Where it fails, it does so on what is spliced, and then
    /// so does every other antiquotation parser there: the leading parsers
    /// of the category are left with the `$` as with any other token. Only
    /// under another category may some parser read `$x:cat`.
    fn antiquoted(&self, category: &str, at: usize) -> Option<bool> {
        match &self.tokens.get(at)?.spliced {
            Spliced::No => None,
            Spliced::Any => Some(true),
            Spliced::Only(only) => Some(only == category),
            Spliced::Other => Some(false),
        }
    }

    /// What Lean's tokenizer reads at `index`: the key under which a category
    /// looks its parsers up.
    fn peek(&self, index: usize) -> Peek {
        let Some(token) = self.tokens.get(index) else {
            return Peek::Nothing;
        };
        if self.alien(index) {
            return Peek::Unknown;
        }
        // A forbidden token cannot be read, and no parser is run.
        if self
            .forbidden
            .last()
            .is_some_and(|forbidden| forbidden.contains(&token.text))
        {
            return Peek::Nothing;
        }
        let reserved = self.reserved(&token.text);
        let word = token
            .text
            .chars()
            .next()
            .is_some_and(|c| self.grammar.id_first(c) || c == '«');
        match token.lexeme {
            // An identifier that is a keyword was read as raw text.
            Lexeme::Atom | Lexeme::Ident if reserved => Peek::Symbol,
            Lexeme::Atom | Lexeme::Ident if word => Peek::Ident,
            Lexeme::Ident | Lexeme::Atom | Lexeme::Other => Peek::Unknown,
            Lexeme::Literal(TokenKind::Num) => Peek::Kinds(&["num"]),
            Lexeme::Literal(TokenKind::Str) => Peek::Kinds(&["str"]),
            Lexeme::Literal(TokenKind::Char) => Peek::Kinds(&["char"]),
            Lexeme::Literal(TokenKind::Name) => Peek::Kinds(&["name"]),
            Lexeme::Literal(TokenKind::Scientific) => Peek::Kinds(&["scientific"]),
            // The digits of a field index are a number to the tokenizer.
            Lexeme::Literal(TokenKind::FieldIdx) => Peek::Kinds(&["num", "scientific"]),
            Lexeme::Literal(_) => Peek::Unknown,
        }
    }

    /// The members of `category`, leading or trailing, that Lean runs when
    /// the next token is the one at `index`: those it cannot index, and
    /// those indexed under the token (`Lean.Parser.indexed`).
    fn members(&mut self, category: &'a str, index: usize, leading: bool) -> Vec<&'a str> {
        let peek = self.peek(index);
        let Some(token) = self.tokens.get(index) else {
            return Vec::new();
        };
        if peek == Peek::Nothing {
            return Vec::new();
        }
        // When the token is not known, neither it nor its kind matters.
        let key = match peek {
            Peek::Unknown => (self.current, category, Lexeme::Other, String::new()),
            _ => (self.current, category, token.lexeme, token.text.clone()),
        };
        let cache = if leading {
            &self.leaders
        } else {
            &self.followers
        };
        if let Some(found) = cache.get(&key) {
            return found.clone();
        }
        let mut found = Vec::new();
        if let Some(members) = self.grammar.categories.get(category) {
            let list: Vec<&'a Member> = if leading {
                &members.leading
            } else {
                &members.trailing
            }
            .iter()
            .filter(|member| self.has(category, &member.name))
            .collect();
            let under = |member: &Member, key: &str| {
                member
                    .index
                    .as_ref()
                    .is_some_and(|tokens| tokens.iter().any(|token| token == key))
            };
            // A dotted identifier is not the name of a symbol.
            let symbol = |member: &Member| !token.text.contains('.') && under(member, &token.text);
            let behavior = if leading {
                members.behavior
            } else {
                Behavior::Default
            };
            let symbols = behavior != Behavior::Default
                && peek == Peek::Ident
                && list.iter().any(|member| symbol(member));
            for member in list {
                let runs = member.index.is_none()
                    || match peek {
                        Peek::Nothing => false,
                        Peek::Unknown => true,
                        Peek::Symbol => under(member, &token.text),
                        Peek::Kinds(kinds) => kinds.iter().any(|kind| under(member, kind)),
                        Peek::Ident => match behavior {
                            Behavior::Default => under(member, "ident"),
                            Behavior::Symbol if symbols => symbol(member),
                            Behavior::Symbol => under(member, "ident"),
                            Behavior::Both => symbol(member) || under(member, "ident"),
                        },
                    };
                if runs {
                    found.push(member.name.as_str());
                }
            }
        }
        let cache = if leading {
            &mut self.leaders
        } else {
            &mut self.followers
        };
        cache.insert(key, found.clone());
        found
    }

    /// Whether the parser of one token is sure to read the token at `index`.
    fn certain(&self, body: &Body, index: usize) -> bool {
        let Some(token) = self.tokens.get(index) else {
            return false;
        };
        if self.alien(index) {
            return false;
        }
        if self
            .forbidden
            .last()
            .is_some_and(|forbidden| forbidden.contains(&token.text))
        {
            return false;
        }
        let reserved = self.reserved(&token.text);
        let word = token
            .text
            .chars()
            .next()
            .is_some_and(|c| self.grammar.id_first(c) || c == '«');
        match body {
            Body::Sym(text) => token.lexeme == Lexeme::Atom && reserved && token.text == *text,
            Body::Unicode(text, ascii) => {
                token.lexeme == Lexeme::Atom
                    && reserved
                    && (token.text == *text || token.text == *ascii)
            }
            Body::NonReserved(text) => {
                matches!(token.lexeme, Lexeme::Atom | Lexeme::Ident) && token.text == *text
            }
            Body::Tok(TokenKind::Ident) => {
                !reserved && word && matches!(token.lexeme, Lexeme::Atom | Lexeme::Ident)
            }
            Body::Tok(
                kind @ (TokenKind::Num
                | TokenKind::Str
                | TokenKind::Char
                | TokenKind::Name
                | TokenKind::Scientific),
            ) => token.lexeme == Lexeme::Literal(*kind),
            _ => false,
        }
    }
}

/// A saved position a guard may be compared with: the start of token
/// `anchor`, or none. `withPositionAfterLinebreak` saves one only after a line
/// break, so which position is in force can depend on the layout. With
/// `after_break`, this one can be in force only when a line break precedes
/// its token.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Possible {
    anchor: Option<usize>,
    after_break: bool,
}

impl Possible {
    fn none() -> Self {
        Self {
            anchor: None,
            after_break: false,
        }
    }

    fn at(token: usize) -> Self {
        Self {
            anchor: Some(token),
            after_break: false,
        }
    }

    /// The positions possible inside `withPositionAfterLinebreak` at `token`.
    ///
    /// The combinator saves a position when the syntax on top of the parser's
    /// stack ends with a line break. That is not simply the previous token:
    /// when the parser is a category alternative tried after others have
    /// failed, the top of the stack is their placeholder, and nothing is
    /// saved. So the outer position may stay in force whatever the layout,
    /// and the new one can only be in force after a line break.
    fn after_linebreak(mut outer: Vec<Possible>, token: usize) -> Vec<Possible> {
        outer.push(Self {
            anchor: Some(token),
            after_break: true,
        });
        outer
    }

    /// `guard` before `token` has the value `expect` against this position.
    fn check(&self, guard: Guard, token: usize, expect: bool) -> Check {
        Check {
            guard,
            token,
            anchor: self.anchor,
            expect,
            after_break: self.after_break,
        }
    }
}

mod continuation;

fn node(stx: &Syntax) -> Option<(String, &[Syntax])> {
    match stx {
        Syntax::Node { kind, children } => Some((kind.to_string(), children)),
        _ => None,
    }
}

fn null(stx: &Syntax) -> Option<&[Syntax]> {
    match stx {
        Syntax::Node { kind, children } if kind.is("null") => Some(children),
        _ => None,
    }
}

/// Whether the syntax is an antiquotation, or several readings of one
/// (`Syntax.isAntiquots`).
fn spliced(stx: &Syntax) -> bool {
    match stx {
        Syntax::Node { kind, children } if kind.is("choice") => {
            !children.is_empty() && children.iter().all(spliced)
        }
        Syntax::Node { kind, .. } => kind.to_string().rsplit('.').next() == Some("antiquot"),
        _ => false,
    }
}

impl<'a, 't> Engine<'a, 't> {
    /// Matches `body` against `nodes[at..]` and passes the end to `next`.
    fn run(
        &mut self,
        body: &'a Body,
        nodes: &'t [Syntax],
        at: usize,
        next: Next<'_, 'a, 't>,
    ) -> bool {
        self.steps += 1;
        if self.steps > 20_000_000 {
            return self.fail("layout analysis exceeded its step budget".to_owned());
        }
        match body {
            Body::Seq(items) => self.sequence(items, 0, nodes, at, next),
            Body::Alt(items) => {
                for (index, item) in items.iter().enumerate() {
                    let snapshot = self.snapshot();
                    for earlier in &items[..index] {
                        self.stopped(earlier, "an earlier alternative", false);
                    }
                    let start = self.cursor;
                    let matched = self.run(item, nodes, at, &mut |engine, end| {
                        // After an alternative that reads an antiquotation
                        // and nothing else, Lean runs the ones after it too,
                        // and prefers what reads further.
                        if end != at + 1 || !nodes.get(at).is_some_and(spliced) {
                            return next(engine, end);
                        }
                        let snapshot = engine.snapshot();
                        for later in &items[index + 1..] {
                            engine.outlasted(later, start);
                        }
                        if next(engine, end) {
                            return true;
                        }
                        engine.restore(snapshot);
                        false
                    });
                    if matched {
                        return true;
                    }
                    self.restore(snapshot);
                }
                false
            }
            Body::Opt(inner) => {
                let Some(children) = nodes.get(at).and_then(null) else {
                    return false;
                };
                if children.is_empty() {
                    let snapshot = self.snapshot();
                    self.stopped(inner, "the optional part", false);
                    if next(self, at + 1) {
                        return true;
                    }
                    self.restore(snapshot);
                    return false;
                }
                self.run(inner, children, 0, &mut |engine, end| {
                    end == children.len() && next(engine, at + 1)
                })
            }
            Body::Many(inner) => {
                let Some(children) = nodes.get(at).and_then(null) else {
                    return false;
                };
                self.repeat(inner, children, 0, &mut |engine, _| next(engine, at + 1))
            }
            Body::Many1(inner) => {
                let Some(children) = nodes.get(at).and_then(null) else {
                    return false;
                };
                // The first iteration is not wrapped, whatever it produces.
                self.run(inner, children, 0, &mut |engine, end| {
                    end > 0
                        && engine
                            .repeat(inner, children, end, &mut |engine, _| next(engine, at + 1))
                })
            }
            Body::SepBy {
                item,
                separator,
                allow_trailing,
                ..
            } => {
                let Some(children) = nodes.get(at).and_then(null) else {
                    return false;
                };
                self.separated(
                    item,
                    separator,
                    *allow_trailing,
                    children,
                    &mut |engine, _| next(engine, at + 1),
                )
            }
            Body::Node(kind, inner) | Body::Lead(kind, _, inner) => {
                let Some(stx) = nodes.get(at) else {
                    return false;
                };
                let Some((actual, children)) = node(stx) else {
                    return false;
                };
                if actual != *kind {
                    return false;
                }
                if is_documentation(stx) {
                    self.cursor += 1;
                    if next(self, at + 1) {
                        return true;
                    }
                    self.cursor -= 1;
                    return false;
                }
                if self.extensions.opaque_token(stx).is_some() {
                    let item_idx = self.token_items.get(self.cursor).copied();
                    let text = item_idx
                        .and_then(|idx| self.items.get(idx))
                        .map(|item| item.text.as_str())
                        .unwrap_or_default();
                    let pinned_col = item_idx.and_then(|idx| {
                        self.pinned_columns
                            .iter()
                            .find_map(|&(item, col)| (item == idx).then_some(col))
                    });
                    if let Err(error) = self.extensions.verify_opaque(stx, text, pinned_col) {
                        return self.fail(error.to_string());
                    }
                    self.cursor += 1;
                    if next(self, at + 1) {
                        return true;
                    }
                    self.cursor -= 1;
                    return false;
                }
                self.origins.push(kind);
                let matched = self.run(inner, children, 0, &mut |engine, end| {
                    if end != children.len() {
                        return false;
                    }
                    let origin = engine.origins.pop();
                    if next(engine, at + 1) {
                        return true;
                    }
                    engine.origins.extend(origin);
                    false
                });
                if !matched {
                    self.origins.pop();
                }
                matched
            }
            Body::Trail(kind, _, _, inner) => {
                // The kinds Lean kept together with this node, because their
                // parsers read equally far.
                let tied = std::mem::take(&mut self.tied);
                let Some((actual, children)) = nodes.get(at).and_then(node) else {
                    return false;
                };
                let Some(category) = self.categories.last().copied() else {
                    return false;
                };
                if actual != *kind || children.is_empty() {
                    return false;
                }
                if !self.category(category, 0, &children[0], false) {
                    return false;
                }
                let left = self.left;
                let (start, first) = (self.cursor, self.clauses.len());
                self.origins.push(kind);
                let matched = self.run(inner, children, 1, &mut |engine, end| {
                    if end != children.len() {
                        return false;
                    }
                    let snapshot = engine.snapshot();
                    engine.competitors(category, kind, start, first, left, &tied);
                    let origin = engine.origins.pop();
                    if next(engine, at + 1) {
                        return true;
                    }
                    engine.origins.extend(origin);
                    engine.restore(snapshot);
                    false
                });
                if !matched {
                    self.origins.pop();
                }
                matched
            }
            Body::Sym(text) | Body::NonReserved(text) => {
                self.atom_node(body, nodes, at, &[text], next)
            }
            Body::RawCh(text) => self.atom_node(body, nodes, at, &[text], &mut |engine, end| {
                // A raw character is read without the whitespace after it,
                // so whatever follows must be adjacent.
                let snapshot = engine.snapshot();
                engine.require(Guard::NoWs);
                if next(engine, end) {
                    return true;
                }
                engine.restore(snapshot);
                false
            }),
            Body::Unicode(text, ascii) => self.atom_node(body, nodes, at, &[text, ascii], next),
            Body::Tok(kind) => self.token_node(body, *kind, nodes, at, next),
            Body::InterpolatedStr(inner) => {
                let Some((kind, children)) = nodes.get(at).and_then(node) else {
                    return false;
                };
                if kind != "interpolatedStrKind" {
                    return false;
                }
                let start = self.cursor;
                self.scopes.push(vec![Possible::none()]);
                let matched = self.interpolated(inner, children, &mut |engine, _| {
                    engine.strings.insert(start, engine.cursor);
                    let scope = engine.scopes.pop();
                    if next(engine, at + 1) {
                        return true;
                    }
                    engine.scopes.extend(scope);
                    false
                });
                if !matched {
                    self.scopes.pop();
                }
                matched
            }
            Body::Cat(category, prec) => {
                let Some(stx) = nodes.get(at) else {
                    return false;
                };
                let snapshot = self.snapshot();
                let start = self.cursor;
                if self.category(category, *prec, stx, true) {
                    self.record(category, *prec, start);
                    if next(self, at + 1) {
                        return true;
                    }
                }
                self.restore(snapshot);
                false
            }
            Body::Guard(guard) => {
                let snapshot = self.snapshot();
                self.require(*guard);
                if next(self, at) {
                    return true;
                }
                self.restore(snapshot);
                false
            }
            Body::Scope(Scope::Open, inner) => {
                // Lean reads what follows with the scoped syntax of the
                // opened namespaces in force. The frontend says which
                // grammar that is, and where the syntax it applies to ends.
                let start = self.cursor;
                let Some(&(end, grammar)) = self.zones.get(&start) else {
                    return self.fail(
                        "the frontend did not say which grammar follows an `open … in`".to_owned(),
                    );
                };
                if !self.admit(grammar) {
                    return false;
                }
                let outer = (self.current, self.context);
                self.contexts += 1;
                let inside = (grammar, self.contexts);
                (self.current, self.context) = inside;
                let matched = self.run(inner, nodes, at, &mut |engine, stop| {
                    if engine.cursor != end {
                        return false;
                    }
                    let fresh = engine.entered.insert(start);
                    (engine.current, engine.context) = outer;
                    if next(engine, stop) {
                        return true;
                    }
                    (engine.current, engine.context) = inside;
                    if fresh {
                        engine.entered.remove(&start);
                    }
                    false
                });
                if !matched {
                    (self.current, self.context) = outer;
                }
                matched
            }
            Body::Scope(kind, inner) => {
                let anchors = match kind {
                    Scope::Position => vec![Possible::at(self.cursor)],
                    Scope::NoPosition | Scope::Open => vec![Possible::none()],
                    Scope::PositionAfterLinebreak => {
                        Possible::after_linebreak(self.anchors(), self.cursor)
                    }
                };
                self.scopes.push(anchors);
                let matched = self.run(inner, nodes, at, &mut |engine, end| {
                    let scope = engine.scopes.pop();
                    if next(engine, end) {
                        return true;
                    }
                    engine.scopes.extend(scope);
                    false
                });
                if !matched {
                    self.scopes.pop();
                }
                matched
            }
            Body::Atomic(inner) => self.run(inner, nodes, at, next),
            Body::Forbid(tokens, inner) => {
                let mut forbidden = self.forbidden.last().cloned().unwrap_or_default();
                forbidden.extend(tokens.split(' ').map(str::to_owned));
                self.restricted(forbidden, inner, nodes, at, next)
            }
            Body::Unforbid(inner) => self.restricted(Vec::new(), inner, nodes, at, next),
            Body::Lookahead(inner) => {
                // The parser looked ahead successfully. If the tokens say it
                // cannot have, Lean did not come this way.
                if self.reads(inner) == Some(false) {
                    return false;
                }
                // Guards in front must pass.
                let snapshot = self.snapshot();
                let ways = self.ahead(inner);
                if let [lits] = ways.as_slice() {
                    for lit in lits {
                        if let continuation::Lit::Pass(met) = lit
                            && met.token == self.cursor
                        {
                            self.require(met.guard);
                        }
                    }
                }
                if next(self, at) {
                    return true;
                }
                self.restore(snapshot);
                false
            }
            Body::NotFollowedBy(inner) => {
                // If the tokens say that `inner` follows, Lean did not come
                // this way.
                if self.reads(inner) == Some(true) {
                    return false;
                }
                let snapshot = self.snapshot();
                self.stopped(inner, "followed by", true);
                if next(self, at) {
                    return true;
                }
                self.restore(snapshot);
                false
            }
            Body::CheckPrec(_)
            | Body::CheckLhsPrec(_)
            | Body::SetLhsPrec(_)
            | Body::Eps
            | Body::Check => next(self, at),
            // Lean reports an error where it recovers from one, and the
            // frontend accepts no module with an error: the parser inside
            // went through.
            Body::Recover(inner) => self.run(inner, nodes, at, next),
            Body::PushNone => {
                nodes
                    .get(at)
                    .and_then(null)
                    .is_some_and(<[Syntax]>::is_empty)
                    && next(self, at + 1)
            }
            Body::Fail => false,
            Body::Eoi => {
                matches!(nodes.get(at), Some(Syntax::Atom(text)) if text.is_empty())
                    && next(self, at + 1)
            }
            // Text read without the token table: what another parser would
            // read there is not what the tree has.
            Body::Raw => self
                .fail("the syntax holds text that Lean reads without its token table".to_owned()),
            Body::Ref(name) => match self.parser(name) {
                Some(inner) => self.run(inner, nodes, at, next),
                None => false,
            },
            Body::Unknown(text) => self.fail(format!(
                "grammar skeleton has an unknown combinator: {text}"
            )),
        }
    }

    fn sequence(
        &mut self,
        items: &'a [Body],
        index: usize,
        nodes: &'t [Syntax],
        at: usize,
        next: Next<'_, 'a, 't>,
    ) -> bool {
        match items.get(index) {
            None => next(self, at),
            Some(item) => self.run(item, nodes, at, &mut |engine, end| {
                engine.sequence(items, index + 1, nodes, end, next)
            }),
        }
    }

    /// Runs `body` with these tokens forbidden, as `withForbidden` does.
    fn restricted(
        &mut self,
        forbidden: Vec<String>,
        body: &'a Body,
        nodes: &'t [Syntax],
        at: usize,
        next: Next<'_, 'a, 't>,
    ) -> bool {
        self.forbidden.push(forbidden);
        let matched = self.run(body, nodes, at, &mut |engine, end| {
            let inner = engine.forbidden.pop();
            if next(engine, end) {
                return true;
            }
            engine.forbidden.extend(inner);
            false
        });
        if !matched {
            self.forbidden.pop();
        }
        matched
    }

    /// One iteration matched against a single child, which Lean wraps in a
    /// null node when the iteration produced several nodes.
    ///
    /// The first match found is kept, as a category node's is: Lean's parsers
    /// do not go back into what they have read either. A repetition then
    /// goes from one item to the next in a loop, and how deep the walk goes
    /// does not grow with the number of items.
    fn iteration(&mut self, body: &'a Body, children: &'t [Syntax], at: usize) -> bool {
        let snapshot = self.snapshot();
        if self.run(body, &children[at..=at], 0, &mut |_, end| end == 1) {
            return true;
        }
        self.restore(snapshot);
        match null(&children[at]) {
            Some(group) if group.len() != 1 => {
                self.run(body, group, 0, &mut |_, end| end == group.len())
            }
            _ => false,
        }
    }

    fn repeat(
        &mut self,
        body: &'a Body,
        children: &'t [Syntax],
        at: usize,
        next: Next<'_, 'a, 't>,
    ) -> bool {
        let snapshot = self.snapshot();
        for at in at..children.len() {
            if !self.iteration(body, children, at) {
                self.restore(snapshot);
                return false;
            }
        }
        self.stopped(body, "another repetition", false);
        if next(self, children.len()) {
            return true;
        }
        self.restore(snapshot);
        false
    }

    fn separated(
        &mut self,
        item: &'a Body,
        separator: &'a Body,
        allow_trailing: bool,
        children: &'t [Syntax],
        next: Next<'_, 'a, 't>,
    ) -> bool {
        let snapshot = self.snapshot();
        let mut expect_item = true;
        for at in 0..children.len() {
            if !self.iteration(if expect_item { item } else { separator }, children, at) {
                self.restore(snapshot);
                return false;
            }
            expect_item = !expect_item;
        }
        if !expect_item {
            // A separator that consumes nothing would still add a node.
            self.stopped(separator, "a separator", true);
        } else if !children.is_empty() && !allow_trailing {
            self.restore(snapshot);
            return false;
        } else {
            self.stopped(item, "another item", false);
        }
        if next(self, children.len()) {
            return true;
        }
        self.restore(snapshot);
        false
    }

    fn interpolated(
        &mut self,
        body: &'a Body,
        children: &'t [Syntax],
        next: Next<'_, 'a, 't>,
    ) -> bool {
        let snapshot = self.snapshot();
        for (at, chunk) in children.iter().enumerate() {
            if matches!(chunk, Syntax::Atom(_)) || chunk.is("interpolatedStrLitKind") {
                self.cursor += count(chunk, self.extensions);
            } else if !self.run(body, &children[at..=at], 0, &mut |_, end| end == 1) {
                self.restore(snapshot);
                return false;
            }
        }
        if next(self, children.len()) {
            return true;
        }
        self.restore(snapshot);
        false
    }

    /// The token at the cursor was read by the parser of one token `body`.
    /// The walk that follows the parsers Lean did not take must agree that
    /// it can be, or it is wrong about what such a parser reads.
    fn read(&mut self, body: &Body) -> bool {
        if self.zone.get(self.cursor) != Some(&self.current) {
            return self.fail(
                "the frontend and the grammar skeleton disagree on where a grammar is in force"
                    .to_owned(),
            );
        }
        if self.fits(body, self.cursor) {
            return true;
        }
        let text = self
            .tokens
            .get(self.cursor)
            .map_or("", |token| token.text.as_str())
            .to_owned();
        self.fail(format!("the grammar does not show how `{text}` was read"))
    }

    fn atom_node(
        &mut self,
        body: &Body,
        nodes: &'t [Syntax],
        at: usize,
        texts: &[&String],
        next: Next<'_, 'a, 't>,
    ) -> bool {
        let Some(Syntax::Atom(actual)) = nodes.get(at) else {
            return false;
        };
        if !texts.contains(&actual) || !self.read(body) {
            return false;
        }
        self.cursor += 1;
        if next(self, at + 1) {
            return true;
        }
        self.cursor -= 1;
        false
    }

    fn token_node(
        &mut self,
        body: &Body,
        kind: TokenKind,
        nodes: &'t [Syntax],
        at: usize,
        next: Next<'_, 'a, 't>,
    ) -> bool {
        let Some(stx) = nodes.get(at) else {
            return false;
        };
        let consumed = match (kind, stx) {
            (TokenKind::Ident | TokenKind::RawIdent, Syntax::Ident { raw, .. }) => {
                usize::from(!raw.is_empty())
            }
            (TokenKind::HygieneInfo, _) if stx.is("hygieneInfo") => count(stx, self.extensions),
            (TokenKind::Ident | TokenKind::RawIdent | TokenKind::HygieneInfo, _) => return false,
            (kind, _) => match node(stx) {
                Some((name, _)) if literal(&name) == Some(kind) => count(stx, self.extensions),
                _ => return false,
            },
        };
        if consumed == 1 && !self.read(body) {
            return false;
        }
        self.cursor += consumed;
        if next(self, at + 1) {
            return true;
        }
        self.cursor -= consumed;
        false
    }

    /// Members of `category` that can produce a node of this shape.
    fn candidates(&mut self, category: &'a str, shape: &str) -> Vec<&'a str> {
        let key = (category, shape.to_owned());
        if let Some(found) = self.kinds.get(&key) {
            return found.clone();
        }
        let mut exact = Vec::new();
        let mut plain = Vec::new();
        if let Some(members) = self.grammar.categories.get(category) {
            for member in members.leading.iter().chain(&members.trailing) {
                let name = member.name.as_str();
                match self.grammar.parsers.get(name).map(top) {
                    Some(Body::Lead(kind, ..) | Body::Trail(kind, ..) | Body::Node(kind, _)) => {
                        if kind == shape {
                            exact.push(name);
                        }
                    }
                    Some(_) => plain.push(name),
                    None => {}
                }
            }
        }
        exact.extend(plain);
        self.kinds.insert(key, exact.clone());
        exact
    }

    /// Analyses a node produced by a `category` call at precedence `prec`.
    fn category(&mut self, category: &'a str, prec: u32, stx: &'t Syntax, outermost: bool) -> bool {
        self.category_among(category, prec, stx, outermost, &[])
    }

    /// Analyses a node produced by a `category` call. `tied` holds the kinds
    /// of the nodes Lean kept together with this one because their parsers
    /// read equally far.
    fn category_among(
        &mut self,
        category: &'a str,
        prec: u32,
        stx: &'t Syntax,
        outermost: bool,
        tied: &[String],
    ) -> bool {
        if let Syntax::Node { kind, children } = stx
            && kind.is("choice")
        {
            let tied: Vec<String> = children
                .iter()
                .filter_map(node)
                .map(|(kind, _)| kind)
                .collect();
            let start = self.snapshot();
            let mut end = None;
            for child in children {
                self.cursor = start.cursor;
                if !self.category_among(category, prec, child, outermost, &tied) {
                    self.restore(start);
                    return false;
                }
                if end.is_some_and(|end| end != self.cursor) {
                    self.restore(start);
                    return false;
                }
                end = Some(self.cursor);
            }
            return true;
        }
        let shape = match stx {
            Syntax::Missing => return self.fail("missing syntax node".to_owned()),
            Syntax::Atom(_) => "<atom>".to_owned(),
            Syntax::Ident { .. } => "<ident>".to_owned(),
            Syntax::Node { kind, .. } => kind.to_string(),
        };
        let nodes = std::slice::from_ref(stx);
        let (start, first) = (self.cursor, self.clauses.len());
        self.categories.push(category);
        if outermost {
            self.precs.push(prec);
        }
        let mut matched = None;
        for name in self.candidates(category, &shape) {
            let Some(body) = self.grammar.parsers.get(name) else {
                continue;
            };
            let snapshot = self.snapshot();
            if matches!(top(body), Body::Trail(..)) {
                self.tied = tied.to_vec();
            }
            let found = self.run(body, nodes, 0, &mut |_, end| end == 1);
            self.tied.clear();
            if found {
                matched = Some((name, body));
                break;
            }
            self.restore(snapshot);
        }
        self.categories.pop();
        let Some((name, body)) = matched else {
            if outermost {
                self.precs.pop();
            }
            return self.fail(format!(
                "no {category} parser in the grammar skeleton produces {shape}"
            ));
        };
        // A leading parser that sets no precedence leaves the highest.
        self.left = precedence(body).unwrap_or(MAX_PREC);
        // A trailing parser's node begins with the node of a leading parser,
        // which is where the leading parsers competed.
        if !matches!(top(body), Body::Trail(..)) {
            self.rivals(category, name, start, first, tied);
        }
        if outermost {
            self.trailing(category);
            self.precs.pop();
        }
        true
    }

    /// The precedence the category parser being matched was called with.
    fn prec(&self) -> u32 {
        self.precs.last().copied().unwrap_or(0)
    }

    /// The guards known to pass in every layout because of the rules added
    /// from `first` on, and those known to fail.
    fn passed(&self, first: usize) -> (HashSet<Check>, HashSet<Check>) {
        let alone = self.clauses[first..]
            .iter()
            .filter_map(|rule| match rule.checks.as_slice() {
                [check] => Some(*check),
                _ => None,
            });
        alone.partition(|check| check.expect)
    }

    /// The leading parser `taken` read the tokens from `start` to the cursor,
    /// adding the rules from `first` on. Lean ran every other leading parser
    /// indexed under the first token, and kept the one that read furthest.
    /// The others must not come to read as far under another layout.
    fn rivals(
        &mut self,
        category: &'a str,
        taken: &'a str,
        start: usize,
        first: usize,
        tied: &[String],
    ) {
        let prec = self.prec();
        let own = self.priority(category, true, |name, _| name == taken, true);
        (self.settled, self.refuted) = self.passed(first);
        self.memo.clear();
        let end = std::mem::replace(&mut self.cursor, start);
        let members = self.members(category, start, true);
        // Lean ran the parser that won, at a precedence that admits it. If
        // the analysis says otherwise, it is wrong about which parsers run.
        let admitted = self
            .grammar
            .parsers
            .get(taken)
            .and_then(precedence)
            .is_none_or(|own| prec <= own);
        if !members.contains(&taken) || !admitted {
            self.inexplicable(&format!(
                "{taken}: the grammar does not show that Lean runs it"
            ));
        }
        // Lean tries the antiquotation of the category first, and where it
        // reads one, runs no other parser (`leadingParser`).
        let members = if taken.ends_with(".pseudo.antiquot") {
            Vec::new()
        } else {
            members
        };
        for name in members {
            let Some(body) = self.grammar.parsers.get(name) else {
                continue;
            };
            let tie = match top(body) {
                Body::Lead(kind, ..) | Body::Node(kind, _) => tied.contains(kind),
                _ => false,
            };
            if name != taken && !tie {
                let ties = self.priority(category, true, |other, _| other == name, false) >= own;
                self.outdone(body, name, end, prec, MAX_PREC, ties);
            }
        }
        self.cursor = end;
        self.settled.clear();
        self.refuted.clear();
    }

    /// The priority of the members of `category` that `wanted` picks by name
    /// and body: the lowest of them, or the highest.
    fn priority(
        &self,
        category: &str,
        leading: bool,
        wanted: impl Fn(&str, Option<&Body>) -> bool,
        lowest: bool,
    ) -> u32 {
        let Some(members) = self.grammar.categories.get(category) else {
            return 0;
        };
        let list = if leading {
            &members.leading
        } else {
            &members.trailing
        };
        let found = list
            .iter()
            .filter(|member| wanted(&member.name, self.grammar.parsers.get(member.name.as_str())))
            .map(|member| member.priority);
        if lowest {
            found.min().unwrap_or(0)
        } else {
            found.max().unwrap_or(u32::MAX)
        }
    }

    /// No trailing parser extended the node that just ended. Those that could
    /// start at the next token must be kept out by their guards.
    fn trailing(&mut self, category: &'a str) {
        for name in self.members(category, self.cursor, false) {
            if let Some(body) = self.grammar.parsers.get(name) {
                self.stopped(body, name, false);
            }
        }
    }

    /// The trailing parser `taken` extended a node of precedence `left`,
    /// reading the tokens from `start` to the cursor and adding the rules
    /// from `first` on. Lean ran every other trailing parser too, and kept
    /// the one that read furthest. The others must not come to read as far
    /// under another layout, unless Lean kept their nodes as well (`tied`).
    fn competitors(
        &mut self,
        category: &'a str,
        taken: &str,
        start: usize,
        first: usize,
        left: u32,
        tied: &[String],
    ) {
        let prec = self.prec();
        let produces = |body: Option<&Body>| matches!(body.map(top), Some(Body::Trail(kind, ..)) if kind == taken);
        let kept = |body: &Body| matches!(top(body), Body::Trail(kind, ..) if tied.contains(kind));
        let own = self.priority(category, false, |_, body| produces(body), true);
        (self.settled, self.refuted) = self.passed(first);
        self.memo.clear();
        let end = std::mem::replace(&mut self.cursor, start);
        let members = self.members(category, start, false);
        // Lean ran the parser that won, at precedences that admit it. If the
        // analysis says otherwise, it is wrong about which parsers run.
        let admitted = members
            .iter()
            .any(|name| match self.grammar.parsers.get(*name).map(top) {
                Some(Body::Trail(kind, own, required, _)) => {
                    kind == taken && prec <= *own && left >= *required
                }
                _ => false,
            });
        if !admitted {
            self.inexplicable(&format!(
                "{taken}: the grammar does not show that Lean runs it"
            ));
        }
        for name in members {
            let Some(body) = self.grammar.parsers.get(name) else {
                continue;
            };
            if !produces(Some(body)) && !kept(body) {
                let ties = self.priority(category, false, |other, _| other == name, false) >= own;
                self.outdone(body, name, end, prec, left, ties);
            }
        }
        self.cursor = end;
        self.settled.clear();
        self.refuted.clear();
    }
}

/// The grammar Lean read each token with: that of its command, or of the
/// innermost `open … in` it follows. Then the syntax after each `open … in`,
/// by its first token: where it ends, and its grammar.
type Zoned = (Vec<usize>, HashMap<usize, (usize, usize)>);

fn zoned(
    header: &Syntax,
    commands: &[Syntax],
    reading: &Reading,
    extensions: &Extensions,
    total: usize,
) -> Option<Zoned> {
    let mut zone = vec![reading.header; count(header, extensions)];
    for (command, &grammar) in commands.iter().zip(&reading.uses) {
        zone.extend(std::iter::repeat_n(grammar, count(command, extensions)));
    }
    if zone.len() != total {
        return None;
    }
    let mut zones = HashMap::new();
    let mut nested: Vec<_> = reading.zones.iter().collect();
    nested.sort_by_key(|zone| (zone.tokens.start, std::cmp::Reverse(zone.tokens.end)));
    for found in nested {
        let tokens = found.tokens.clone();
        if tokens.end > total
            || found.grammar >= reading.grammars.len()
            || zones
                .insert(tokens.start, (tokens.end, found.grammar))
                .is_some()
        {
            return None;
        }
        zone[tokens].fill(found.grammar);
    }
    Some((zone, zones))
}

/// The grammar Lean read each token of the module with, as an index into
/// the grammars of `reading`.
pub(crate) fn grammars(
    tree: &Syntax,
    reading: &Reading,
    extensions: &Extensions,
) -> Result<Vec<usize>> {
    let module = tree.node("Lean.Parser.Module.module", 2)?;
    let commands = module[1].list()?;
    let total = count(tree, extensions);
    let unread = || {
        unsupported(
            "cannot derive layout rules: the frontend did not say which grammar read each token",
        )
    };
    if reading.uses.len() != commands.len()
        || reading
            .uses
            .iter()
            .chain([&reading.header])
            .any(|&grammar| grammar >= reading.grammars.len())
    {
        return Err(unread());
    }
    zoned(&module[0], commands, reading, extensions, total)
        .map(|(zone, _)| zone)
        .ok_or_else(unread)
}

/// The clauses every layout of this module must satisfy to parse the same
/// way. `items[token]` is the item holding each token; the last entry is the
/// end of the file. `reading` holds the grammars Lean read the module with,
/// and where each was in force.
pub(crate) fn analyze(
    grammar: &Grammar,
    tree: &Syntax,
    items: &[usize],
    reading: &Reading,
    source_items: &[Item],
    extensions: &Extensions,
    pinned_columns: &[(usize, usize)],
) -> Result<Vec<Clause>> {
    let mut tokens = Vec::new();
    collect(tree, Lexeme::Atom, &Spliced::No, extensions, &mut tokens);
    let total = tokens.len();
    if items.len() != total + 1 {
        return Err(unsupported(
            "cannot derive layout rules: the syntax tree and the source disagree on the tokens",
        ));
    }
    let module = tree.node("Lean.Parser.Module.module", 2)?;
    let commands = module[1].list()?;
    let unread = || {
        unsupported(
            "cannot derive layout rules: the frontend did not say which grammar read each token",
        )
    };
    if reading.uses.len() != commands.len()
        || reading
            .uses
            .iter()
            .chain([&reading.header])
            .any(|&grammar| grammar >= reading.grammars.len())
    {
        return Err(unread());
    }
    let (zone, zones) =
        zoned(&module[0], commands, reading, extensions, total).ok_or_else(unread)?;
    let known = grammar
        .categories
        .iter()
        .flat_map(|(category, members)| {
            let members = members.leading.iter().chain(&members.trailing);
            members.map(move |member| (category.as_str(), member.name.as_str()))
        })
        .collect();
    // Lean lets a parser read an antiquotation in place of what it normally
    // reads, and the grammar data leaves that out. Every antiquotation
    // parser reads a `$` and then requires that no whitespace follows it, so
    // with whitespace after a `$` none can read anything there. The `$` of
    // an antiquotation in the tree is the exception, and the walk takes care
    // at it. After a symbol, `%$x` is an antiquotation too, unless
    // whitespace precedes the `%`.
    let symbol = |token: &Token, text: &str| token.lexeme == Lexeme::Atom && token.text == text;
    let dollars = || {
        tokens
            .iter()
            .enumerate()
            .filter(|(_, token)| symbol(token, "$"))
    };
    let spaced: HashSet<usize> = dollars()
        .filter(|(_, token)| token.spliced == Spliced::No)
        .map(|(index, _)| index + 1)
        .collect();
    let apart: Vec<usize> = dollars()
        .filter(|(index, token)| {
            token.spliced != Spliced::No && *index > 0 && symbol(&tokens[index - 1], "%")
        })
        .map(|(index, _)| index - 1)
        .collect();
    let ws = |token| Check {
        guard: Guard::Ws,
        token,
        anchor: None,
        expect: true,
        after_break: false,
    };
    let mut antiquotation: Vec<Rule> = Vec::new();
    for &token in &spaced {
        let origin = "antiquotation: whitespace follows a `$` that starts none".to_owned();
        antiquotation.push(Rule {
            checks: vec![ws(token)],
            origin,
            necessary: false,
        });
    }
    for token in apart {
        let origin = "antiquotation: whitespace precedes a `%` before one".to_owned();
        antiquotation.push(Rule {
            checks: vec![ws(token)],
            origin,
            necessary: false,
        });
    }
    antiquotation.sort_by_key(|rule| rule.checks[0].token);
    let mut engine = Engine {
        grammar,
        extensions,
        items: source_items,
        token_items: items,
        pinned_columns,
        reading,
        current: reading.header,
        zone,
        zones,
        entered: HashSet::new(),
        context: 0,
        contexts: 0,
        splice: None,
        spaced,
        known,
        strangers: vec![None; reading.grammars.len()],
        extras: RefCell::new(HashMap::new()),
        tokens,
        cursor: 0,
        scopes: vec![vec![Possible::none()]],
        clauses: Vec::new(),
        origins: Vec::new(),
        categories: Vec::new(),
        precs: Vec::new(),
        left: MAX_PREC,
        tied: Vec::new(),
        forbidden: Vec::new(),
        kinds: HashMap::new(),
        leaders: HashMap::new(),
        followers: HashMap::new(),
        calls: Vec::new(),
        called: HashMap::new(),
        strings: HashMap::new(),
        limit: usize::MAX,
        settled: HashSet::new(),
        refuted: HashSet::new(),
        memo: HashMap::new(),
        active: HashSet::new(),
        probing: Vec::new(),
        unanchored: Rc::new(vec![Possible::none()]),
        spent: 0,
        budget: BUDGET_BASE + BUDGET_PER_TOKEN * total,
        failure: None,
        steps: 0,
        tree: std::marker::PhantomData,
    };
    let header = grammar
        .parsers
        .get("Lean.Parser.Module.header")
        .ok_or_else(|| unsupported("the grammar skeleton has no module header"))?;
    let mut matched =
        engine.admit(reading.header) && engine.run(header, &module[..1], 0, &mut |_, end| end == 1);
    let commands = &commands[..commands.len().saturating_sub(1)];
    for (command, &grammar) in commands.iter().zip(&reading.uses) {
        if !matched {
            break;
        }
        engine.contexts += 1;
        (engine.current, engine.context) = (grammar, engine.contexts);
        // Lean parses each top-level command in a position scope of its own.
        engine.scopes = vec![vec![Possible::at(engine.cursor)]];
        matched = engine.admit(grammar) && engine.category("command", 0, command, true);
    }
    if !matched || engine.cursor != total {
        let reason = match engine.failure {
            Some((reached, reason)) => {
                let ahead: Vec<&str> = engine
                    .tokens
                    .iter()
                    .skip(reached)
                    .take(6)
                    .map(|token| token.text.as_str())
                    .collect();
                format!("{reason}, at `{}`", ahead.join(" "))
            }
            None => format!(
                "syntax tree does not match the grammar skeleton near token {}",
                engine.cursor
            ),
        };
        return Err(unsupported(format!("cannot derive layout rules: {reason}")));
    }
    if engine.entered.len() != engine.zones.len() {
        return Err(unread());
    }
    if engine.spent > engine.budget {
        return Err(unsupported(
            "cannot derive layout rules: following the parsers not taken exceeded its step budget",
        ));
    }
    engine.clauses.extend(antiquotation);
    let mut clauses: Vec<Clause> = engine
        .clauses
        .into_iter()
        .map(|rule| {
            let mut atoms = Vec::with_capacity(rule.checks.len());
            let mut exact = true;
            for check in &rule.checks {
                let (atom, check_exact) = check.atom(items).ok_or_else(|| {
                    unsupported("cannot derive layout rules: a rule names a token past the end")
                })?;
                exact &= check_exact;
                atoms.push(atom);
            }
            Ok(Clause {
                atoms,
                origin: rule.origin,
                necessary: rule.necessary && exact,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    for &(item_idx, col) in pinned_columns {
        clauses.push(Clause {
            atoms: vec![Atom {
                guard: Guard::ColIs,
                token: item_idx,
                anchor: Some(col),
                expect: true,
                after_break: false,
            }],
            origin: format!("extension column pin at column {col}"),
            necessary: false,
        });
    }
    Ok(clauses)
}

/// What is on top of Lean's syntax stack when a parser runs.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Top {
    /// Syntax with no token in it, or syntax another parser left.
    Hollow,
    /// An empty list, on syntax that ends with the last token read.
    Skipped,
    /// Syntax that ends with the last token read.
    Solid,
}

/// Whether the parser is sure to read a token.
fn stack_reads(grammar: &Grammar, body: &Body, seen: &mut Vec<String>) -> bool {
    match body {
        Body::Sym(_)
        | Body::NonReserved(_)
        | Body::Unicode(..)
        | Body::RawCh(_)
        | Body::Cat(..)
        | Body::InterpolatedStr(_)
        | Body::Raw
        | Body::Trail(..)
        | Body::Fail => true,
        Body::Tok(kind) => *kind != TokenKind::HygieneInfo,
        Body::Seq(items) => items.iter().any(|item| stack_reads(grammar, item, seen)),
        Body::Alt(items) => items.iter().all(|item| stack_reads(grammar, item, seen)),
        Body::SepBy { item, nonempty, .. } => *nonempty && stack_reads(grammar, item, seen),
        Body::Many1(inner)
        | Body::Node(_, inner)
        | Body::Lead(_, _, inner)
        | Body::Scope(_, inner)
        | Body::Atomic(inner)
        | Body::Forbid(_, inner)
        | Body::Unforbid(inner) => stack_reads(grammar, inner, seen),
        Body::Ref(name) => {
            if seen.contains(name) {
                return false;
            }
            seen.push(name.clone());
            let result = grammar
                .parsers
                .get(name)
                .is_some_and(|inner| stack_reads(grammar, inner, seen));
            seen.pop();
            result
        }
        _ => false,
    }
}

/// What is on top of the stack after `body`. A node holds whatever its
/// parser pushed, so it ends with the last token read if there is one.
fn stack_after(grammar: &Grammar, body: &Body, before: Top, seen: &mut Vec<String>) -> Top {
    let solid = |reads: bool| if reads { Top::Solid } else { Top::Hollow };
    // An empty list is skipped by `ws` and `noWs`, not by `linebreak`.
    let skipped = before.min(Top::Skipped);
    match body {
        Body::Guard(_)
        | Body::CheckPrec(_)
        | Body::CheckLhsPrec(_)
        | Body::SetLhsPrec(_)
        | Body::Lookahead(_)
        | Body::NotFollowedBy(_)
        | Body::Eps
        | Body::Check
        | Body::Fail => before,
        // It takes over the whitespace after the syntax before it.
        Body::Tok(TokenKind::HygieneInfo) => before,
        Body::Seq(items) => items
            .iter()
            .fold(before, |top, item| stack_after(grammar, item, top, seen)),
        Body::Alt(items) => items
            .iter()
            .map(|item| stack_after(grammar, item, before, seen))
            .min()
            .unwrap_or(before),
        Body::Opt(inner) | Body::Many(inner) => {
            solid(stack_reads(grammar, inner, &mut Vec::new())).min(skipped)
        }
        Body::SepBy {
            item,
            nonempty: false,
            ..
        } => solid(stack_reads(grammar, item, &mut Vec::new())).min(skipped),
        Body::PushNone => skipped,
        Body::Many1(_) | Body::SepBy { .. } | Body::Node(..) | Body::Lead(..) => {
            solid(stack_reads(grammar, body, &mut Vec::new()))
        }
        Body::Scope(_, inner)
        | Body::Atomic(inner)
        | Body::Forbid(_, inner)
        | Body::Unforbid(inner)
        | Body::Recover(inner) => stack_after(grammar, inner, before, seen),
        Body::Ref(name) => {
            if seen.contains(name) {
                return Top::Hollow;
            }
            seen.push(name.clone());
            let result = grammar.parsers.get(name).map_or(Top::Hollow, |inner| {
                stack_after(grammar, inner, before, seen)
            });
            seen.pop();
            result
        }
        Body::Eoi | Body::Unknown(_) => Top::Hollow,
        _ => Top::Solid,
    }
}

/// Records the guards and scopes of `body` that read the top of the stack,
/// and whether it ends there with the last token read.
fn exposed_guards(
    grammar: &Grammar,
    body: &Body,
    before: Top,
    root: &str,
    visited: &mut HashSet<(String, Top)>,
    sites: &mut Vec<(String, bool)>,
) {
    let wrapped = |item: &Body, before: Top| {
        if stack_reads(grammar, item, &mut Vec::new()) {
            Top::Solid
        } else {
            stack_after(grammar, item, before, &mut Vec::new())
        }
    };
    match body {
        Body::Guard(Guard::Ws | Guard::NoWs) => {
            sites.push((format!("{root} ws"), before != Top::Hollow))
        }
        Body::Guard(Guard::Linebreak) => {
            sites.push((format!("{root} linebreak"), before == Top::Solid))
        }
        Body::Scope(kind, inner) => {
            if *kind == Scope::PositionAfterLinebreak {
                sites.push((
                    format!("{root} positionAfterLinebreak"),
                    before == Top::Solid,
                ));
            }
            exposed_guards(grammar, inner, before, root, visited, sites);
        }
        Body::Seq(items) => {
            let mut top = before;
            for item in items {
                exposed_guards(grammar, item, top, root, visited, sites);
                top = stack_after(grammar, item, top, &mut Vec::new());
            }
        }
        Body::Alt(items) => {
            for item in items {
                exposed_guards(grammar, item, before, root, visited, sites);
            }
        }
        Body::Many(inner) | Body::Many1(inner) => {
            exposed_guards(grammar, inner, before, root, visited, sites);
            exposed_guards(grammar, inner, wrapped(inner, before), root, visited, sites);
        }
        Body::SepBy {
            item, separator, ..
        } => {
            exposed_guards(grammar, item, before, root, visited, sites);
            let listed = wrapped(item, before);
            exposed_guards(grammar, separator, listed, root, visited, sites);
            exposed_guards(
                grammar,
                item,
                wrapped(separator, listed),
                root,
                visited,
                sites,
            );
        }
        Body::Trail(_, _, _, inner) => {
            exposed_guards(grammar, inner, Top::Solid, root, visited, sites)
        }
        Body::Opt(inner)
        | Body::Node(_, inner)
        | Body::Lead(_, _, inner)
        | Body::Atomic(inner)
        | Body::Lookahead(inner)
        | Body::NotFollowedBy(inner)
        | Body::Forbid(_, inner)
        | Body::Unforbid(inner)
        | Body::Recover(inner) => exposed_guards(grammar, inner, before, root, visited, sites),
        Body::InterpolatedStr(inner) => {
            exposed_guards(grammar, inner, Top::Solid, root, visited, sites)
        }
        Body::Ref(name) => {
            if visited.insert((name.clone(), before))
                && let Some(inner) = grammar.parsers.get(name)
            {
                exposed_guards(grammar, inner, before, root, visited, sites);
            }
        }
        _ => {}
    }
}

/// Checks that on-demand extracted parsers satisfy the same stack-guard
/// invariant verified for the bundled grammar.
pub(crate) fn validate_extra_parsers(
    grammar: &Grammar,
    extra_members: &[(String, String)],
) -> Result<()> {
    let mut sites = Vec::new();
    for (category, member) in extra_members {
        let Some(body) = grammar.parsers.get(member) else {
            return Err(Error::new(
                ErrorKind::Unsupported,
                format!("the {category} syntax {member} has no extracted skeleton"),
            ));
        };
        let root = format!("{category} {member}");
        let mut visited = HashSet::new();
        exposed_guards(grammar, body, Top::Hollow, &root, &mut visited, &mut sites);
    }
    if let Some((site, _)) = sites.into_iter().find(|(_, safe)| !safe) {
        return Err(Error::new(
            ErrorKind::Unsupported,
            format!("extracted parser guard reads an uncertain stack position: {site}"),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a parser can meet before it consumes a token: the guards whose
    /// outcome the parser does not fix itself, and whether the parser can
    /// finish without consuming anything. Inside a scope the parser opens
    /// (`anchored`), a positional guard compares the token with its own
    /// position or with none, so it is left out.
    fn opening(
        grammar: &Grammar,
        body: &Body,
        anchored: bool,
        seen: &mut Vec<String>,
        found: &mut Vec<String>,
    ) -> bool {
        match body {
            Body::Seq(items) => items
                .iter()
                .all(|item| opening(grammar, item, anchored, seen, found)),
            Body::Alt(items) => {
                let mut nullable = false;
                for item in items {
                    nullable |= opening(grammar, item, anchored, seen, found);
                }
                nullable
            }
            Body::Opt(inner)
            | Body::Many(inner)
            | Body::Lookahead(inner)
            | Body::NotFollowedBy(inner) => {
                opening(grammar, inner, anchored, seen, found);
                true
            }
            Body::SepBy { item, nonempty, .. } => {
                opening(grammar, item, anchored, seen, found) || !nonempty
            }
            Body::Many1(inner)
            | Body::Node(_, inner)
            | Body::Lead(_, _, inner)
            | Body::Atomic(inner)
            | Body::Forbid(_, inner)
            | Body::Unforbid(inner)
            | Body::Recover(inner)
            | Body::Scope(Scope::Open, inner)
            | Body::InterpolatedStr(inner) => opening(grammar, inner, anchored, seen, found),
            Body::Scope(Scope::PositionAfterLinebreak, inner) => {
                found.push("positionAfterLinebreak".to_owned());
                opening(grammar, inner, anchored, seen, found)
            }
            Body::Scope(Scope::Position | Scope::NoPosition, inner) => {
                opening(grammar, inner, true, seen, found)
            }
            Body::Guard(guard) => {
                if !positional(*guard) || !anchored {
                    found.push(format!("{guard:?}"));
                }
                true
            }
            Body::Ref(name) => {
                if seen.contains(name) {
                    return false;
                }
                seen.push(name.clone());
                grammar
                    .parsers
                    .get(name)
                    .is_some_and(|inner| opening(grammar, inner, anchored, seen, found))
            }
            Body::CheckPrec(_)
            | Body::CheckLhsPrec(_)
            | Body::SetLhsPrec(_)
            | Body::PushNone
            | Body::Eps
            | Body::Check => true,
            Body::Tok(TokenKind::HygieneInfo) => true,
            // A trailing parser runs with its left-hand side on the stack.
            Body::Trail(..) => false,
            Body::Sym(_)
            | Body::NonReserved(_)
            | Body::Unicode(..)
            | Body::Tok(_)
            | Body::RawCh(_)
            | Body::Cat(..)
            | Body::Fail
            | Body::Eoi
            | Body::Raw
            | Body::Unknown(_) => false,
        }
    }

    /// `ws` and `noWs` read the whitespace after the last syntax on the
    /// parser's stack that is not an empty list, and `linebreak` and
    /// `withPositionAfterLinebreak` after the syntax on top of it. The rules
    /// take that to be the whitespace before the next token. It is, as long
    /// as the syntax in question ends with the last token read: not if it has
    /// no token in it, and not at the start of a leading parser, where it is
    /// whatever the parsers tried before have left.
    ///
    /// This follows every parser from the categories down and finds one
    /// exception, which `Possible::after_linebreak` handles. The test fails
    /// when a toolchain adds another.
    #[test]
    fn the_guards_read_the_whitespace_before_the_next_token() {
        let grammar = Grammar::bundled().unwrap();
        let mut sites = Vec::new();
        for (category, members) in &grammar.categories {
            for member in members.leading.iter().chain(&members.trailing) {
                let root = format!("{category} {}", member.name);
                let mut visited = HashSet::new();
                exposed_guards(
                    grammar,
                    &grammar.parsers[&member.name],
                    Top::Hollow,
                    &root,
                    &mut visited,
                    &mut sites,
                );
            }
        }
        let header = &grammar.parsers["Lean.Parser.Module.header"];
        exposed_guards(
            grammar,
            header,
            Top::Hollow,
            "header",
            &mut HashSet::new(),
            &mut sites,
        );
        let mut unsafe_sites: Vec<&str> = sites
            .iter()
            .filter(|(_, safe)| !safe)
            .map(|(site, _)| site.as_str())
            .collect();
        unsafe_sites.sort_unstable();
        unsafe_sites.dedup();
        assert_eq!(
            unsafe_sites,
            ["doElem Lean.Parser.Term.doIf positionAfterLinebreak"]
        );
        // The walk reaches the guards it is about.
        let reached = |kind: &str| {
            sites
                .iter()
                .filter(|(site, safe)| *safe && site.ends_with(kind))
                .count()
        };
        assert!(
            reached(" ws") > 200 && reached(" linebreak") > 10,
            "{} {}",
            reached(" ws"),
            reached(" linebreak")
        );
    }

    /// The guards in front of trailing parsers, which decide most longest
    /// matches between them: only `term` has any, in two families that
    /// exclude each other. An application needs whitespace before its
    /// argument, and the others forbid it. A change here is worth a look at
    /// `competitors`.
    #[test]
    fn guarded_trailing_parsers_are_applications_or_adjacent() {
        let grammar = Grammar::bundled().unwrap();
        let mut families = Vec::new();
        for (category, members) in &grammar.categories {
            for member in &members.trailing {
                let name = &member.name;
                let Body::Trail(_, _, _, inner) = top(&grammar.parsers[name]) else {
                    continue;
                };
                let mut found = Vec::new();
                opening(grammar, inner, false, &mut vec![name.clone()], &mut found);
                found.sort();
                found.dedup();
                if !found.is_empty() {
                    families.push(format!("{category} {}", found.join(" ")));
                }
            }
        }
        families.sort();
        families.dedup();
        assert_eq!(families, ["term ColGt Ws", "term NoWs"]);
    }

    #[test]
    fn checks_are_located_at_items() {
        // Tokens 0, 1 and 2 are items 0, 2 and 3: a comment follows the first.
        let items = [0, 2, 3, 4];
        let check = |guard, token, anchor, after_break| Check {
            guard,
            token,
            anchor,
            expect: true,
            after_break,
        };
        let atom = |guard, token, anchor, after_break| {
            Some(Atom {
                guard,
                token,
                anchor,
                expect: true,
                after_break,
            })
        };
        // A gap guard reads everything since the previous token.
        assert_eq!(
            check(Guard::Ws, 1, None, false)
                .atom(&items)
                .map(|(a, _)| a),
            atom(Guard::Ws, 2, Some(0), false)
        );
        assert_eq!(
            check(Guard::NoWs, 0, None, false)
                .atom(&items)
                .map(|(a, _)| a),
            atom(Guard::NoWs, 0, None, false)
        );
        assert_eq!(
            check(Guard::ColGe, 2, Some(1), false)
                .atom(&items)
                .map(|(a, _)| a),
            atom(Guard::ColGe, 3, Some(2), false)
        );
        // The line break may be before the comment, so the atom speaks of every layout.
        assert_eq!(
            check(Guard::ColGe, 2, Some(1), true).atom(&items),
            Some((atom(Guard::ColGe, 3, Some(2), false).unwrap(), false))
        );
        assert_eq!(
            check(Guard::ColGe, 3, Some(2), true).atom(&items),
            Some((atom(Guard::ColGe, 4, Some(3), true).unwrap(), true))
        );
        assert_eq!(check(Guard::ColGe, 4, Some(2), false).atom(&items), None);
    }
}
