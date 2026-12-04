use crate::ext::Extensions;
use crate::frontend::Syntax;
use crate::grammar::{Body, Grammar, TokenKind};
use crate::layout_core::Guard;
use crate::{Error, ErrorKind, Result};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Role {
    FileStart,
    FileEnd,
    Command,
    Import,
    Documentation,
    Tight,
    Attached,
    Flow(usize),
    Header(usize),
    Block(usize),
    Peer(usize),
}

impl Role {
    pub(crate) fn separators(self, empty: bool) -> Vec<String> {
        match self {
            Self::FileStart => vec![String::new()],
            Self::FileEnd => vec![if empty { "" } else { "\n" }.to_owned()],
            Self::Command => vec!["\n\n".to_owned()],
            Self::Import | Self::Documentation => vec!["\n".to_owned()],
            Self::Tight => vec![String::new()],
            Self::Attached => vec![" ".to_owned()],
            Self::Flow(base) => vec![" ".to_owned(), format!("\n{}", " ".repeat(base + 2))],
            Self::Header(base) => vec![" ".to_owned(), format!("\n{}", " ".repeat(base + 4))],
            Self::Block(base) => vec![format!("\n{}", " ".repeat(base + 2))],
            Self::Peer(base) => vec![format!("\n{}", " ".repeat(base))],
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Boundary {
    pub(crate) role: Role,
    pub(crate) base: usize,
}

struct Classifier<'a> {
    boundaries: Vec<Boundary>,
    grammar: &'a Grammar,
    extensions: &'a Extensions,
}

#[derive(Clone, Copy)]
struct GapState {
    first: bool,
    tight_next: bool,
    flow_next: bool,
    doc_next: bool,
    peer_next: bool,
    allow_flow: bool,
}

impl GapState {
    fn new(allow_flow: bool) -> Self {
        Self {
            first: true,
            tight_next: false,
            flow_next: false,
            doc_next: false,
            peer_next: false,
            allow_flow,
        }
    }

    fn is_open_delim(self, text: &str) -> bool {
        text.ends_with(['(', '[', '{', '⟨', '⦃', '⟦', '⌜'])
            || (self.allow_flow
                && matches!(text, "↑" | "⇑" | "↥" | "~~~" | "s!" | "m!" | "f!" | "v!"))
    }

    fn is_close_or_punct(text: &str) -> bool {
        matches!(text, ")" | "]" | "}" | "⟩" | "⦄" | "⟧" | "⌝" | "," | ";") || text.ends_with(']')
    }

    fn mark_token(self, classifier: &mut Classifier, index: usize, ctx: Context, close: bool) {
        if self.first {
            return;
        }
        if self.doc_next {
            classifier.mark(
                index,
                if ctx.base == 0 {
                    Role::Documentation
                } else {
                    Role::Peer(ctx.base)
                },
                ctx.base,
            );
        } else if self.peer_next {
            classifier.mark(index, Role::Peer(ctx.base), ctx.base);
        } else if self.tight_next || close {
            classifier.mark(index, Role::Tight, ctx.base);
        } else if self.flow_next {
            classifier.mark(index, ctx.continuation(), ctx.base);
        } else {
            classifier.mark(index, Role::Attached, ctx.base);
        }
    }

    fn after_atom(&mut self, text: &str) {
        self.first = false;
        self.doc_next = false;
        self.peer_next = false;
        self.tight_next = self.is_open_delim(text);
        self.flow_next = self.allow_flow
            && !self.tight_next
            && !matches!(text, ")" | "]" | "}" | "⟩" | "⦄" | "⟧" | "⌝")
            && (!Self::is_close_or_punct(text) || matches!(text, "," | ";"));
    }

    fn after_value(&mut self) {
        self.first = false;
        self.doc_next = false;
        self.peer_next = false;
        self.tight_next = false;
        self.flow_next = false;
    }
}

fn literal_kind(kind: TokenKind) -> Option<&'static str> {
    match kind {
        TokenKind::Num => Some("num"),
        TokenKind::Str => Some("str"),
        TokenKind::Char => Some("char"),
        TokenKind::Name => Some("name"),
        TokenKind::Scientific => Some("scientific"),
        TokenKind::FieldIdx => Some("fieldIdx"),
        TokenKind::Hexnum => Some("hexnum"),
        TokenKind::Ident | TokenKind::RawIdent | TokenKind::HygieneInfo => None,
    }
}

#[derive(Clone, Copy)]
struct Context {
    base: usize,
    header: bool,
}

enum ArmBody {
    Term,
    Do,
    Tactic,
}

impl Context {
    fn body(base: usize) -> Self {
        Self {
            base,
            header: false,
        }
    }

    fn continuation(self) -> Role {
        if self.header {
            Role::Header(self.base)
        } else {
            Role::Flow(self.base)
        }
    }
}

impl Classifier<'_> {
    fn mark(&mut self, index: usize, role: Role, base: usize) {
        self.boundaries[index] = Boundary { role, base };
    }

    fn token(&mut self, stx: &Syntax, base: usize) -> Result<usize> {
        match stx {
            Syntax::Atom(text) if !text.is_empty() => {}
            Syntax::Ident { raw, .. } if !raw.is_empty() => {}
            _ => return Err(stx.unsupported()),
        }
        let index = self.boundaries.len();
        self.boundaries.push(Boundary {
            role: Role::Attached,
            base,
        });
        Ok(index)
    }

    fn atom(&mut self, stx: &Syntax, expected: &str, base: usize) -> Result<usize> {
        if !matches!(stx, Syntax::Atom(value) if value == expected) {
            return Err(stx.unsupported());
        }
        self.token(stx, base)
    }

    fn ident(&mut self, stx: &Syntax, base: usize) -> Result<usize> {
        if !matches!(stx, Syntax::Ident { raw, .. } if !raw.is_empty()) {
            return Err(stx.unsupported());
        }
        self.token(stx, base)
    }

    fn tight_atom(&mut self, stx: &Syntax, expected: &str, base: usize) -> Result<()> {
        let index = self.atom(stx, expected, base)?;
        self.mark(index, Role::Tight, base);
        Ok(())
    }

    fn block_row(&mut self, start: usize, base: usize, first: bool) {
        self.mark(
            start,
            if first {
                Role::Block(base)
            } else {
                Role::Peer(base + 2)
            },
            base + 2,
        );
    }

    fn term_list(&mut self, stx: &Syntax, ctx: Context, mut role: Role) -> Result<()> {
        for part in stx.list()? {
            if matches!(part, Syntax::Atom(text) if text == ",") {
                self.tight_atom(part, ",", ctx.base)?;
                role = ctx.continuation();
            } else if part.is("null") {
                self.term_list(part, ctx, role)?;
            } else {
                self.term_after(part, ctx, role)?;
            }
        }
        Ok(())
    }

    fn is_block_binding(stx: &Syntax) -> Result<bool> {
        for kind in [
            "Lean.Parser.Term.let",
            "Lean.Parser.Term.have",
            "Lean.Parser.Term.haveI",
            "Lean.Parser.Term.letI",
            "Lean.Parser.Term.letrec",
            "Lean.Parser.Term.suffices",
            "Lean.Parser.Term.termReturn",
            "termIfLet",
            "Lean.Parser.Term.assert",
            "Lean.Parser.Term.dbgTrace",
            "Lean.Parser.Term.debugAssert",
            "Lean.Parser.Term.idbg",
            "Lean.Parser.Term.letExpr",
            "Lean.Parser.Term.let_delayed",
            "Lean.Parser.Term.let_fun",
            "Lean.Parser.Term.let_tmp",
        ] {
            if stx.is(kind) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn is_block_do_elem(stx: &Syntax) -> bool {
        [
            "Lean.Parser.Term.doIf",
            "Lean.Parser.Term.doMatch",
            "Lean.Parser.Term.doMatchExpr",
            "Lean.Parser.Term.doFor",
            "Lean.Parser.Term.doWhile",
            "Lean.Parser.Term.doUnless",
            "Lean.Parser.Term.doTry",
            "Lean.Parser.Term.doRepeat",
            "Lean.Parser.Term.doNested",
            "Lean.Parser.Term.doReturn",
            "Lean.Parser.Term.doLet",
            "Lean.Parser.Term.doLetArrow",
            "Lean.Parser.Term.doLetElse",
            "Lean.Parser.Term.doLetExpr",
            "Lean.Parser.Term.doLetMetaExpr",
        ]
        .iter()
        .any(|kind| stx.is(kind))
    }

    fn contains_indented_block(stx: &Syntax) -> bool {
        match stx {
            Syntax::Node { kind, children } => {
                kind.is("Lean.Parser.Term.do")
                    || kind.is("Lean.Parser.Term.byTactic")
                    || kind.is("Lean.Parser.Term.byTactic'")
                    || children.iter().any(Self::contains_indented_block)
            }
            _ => false,
        }
    }

    fn term_after(&mut self, stx: &Syntax, ctx: Context, role: Role) -> Result<usize> {
        if matches!(role, Role::Flow(_) | Role::Header(_)) && Self::is_block_binding(stx)? {
            let base = ctx.base + 2;
            let start = self.term(stx, Context::body(base))?;
            self.mark(start, Role::Block(ctx.base), base);
            return Ok(start);
        }
        let start = self.term(stx, ctx)?;
        self.mark(
            start,
            if (stx.is("Lean.Parser.Term.byTactic") || stx.is("Lean.Parser.Term.byTactic'"))
                && matches!(role, Role::Flow(_) | Role::Header(_) | Role::Attached)
            {
                Role::Attached
            } else {
                role
            },
            ctx.base,
        );
        Ok(start)
    }

    fn term(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        if matches!(stx, Syntax::Ident { .. }) {
            return self.ident(stx, ctx.base);
        }
        let Syntax::Node { kind, children } = stx else {
            return Err(stx.unsupported());
        };
        if kind.is("choice") {
            let start = self.boundaries.len();
            for alternative in children {
                if let Ok(index) = self.term(alternative, ctx) {
                    // A break can make Lean discard an otherwise valid alternative
                    // (e.g. set notation versus a record with punned fields).
                    for boundary in &mut self.boundaries[start..] {
                        if matches!(boundary.role, Role::Flow(_) | Role::Header(_)) {
                            boundary.role = Role::Attached;
                        }
                    }
                    if alternative.is("term{_}") && children.iter().any(Self::bare_record_puns) {
                        self.space_inline_record(index, ctx.base);
                    }
                    return Ok(index);
                }
                self.boundaries.truncate(start);
            }
            return Err(stx.unsupported());
        }
        for literal in ["num", "scientific", "str", "char"] {
            if kind.is(literal) {
                let args = stx.node(literal, 1)?;
                if !matches!(args[0], Syntax::Atom(_)) {
                    return Err(stx.unsupported());
                }
                return self.token(&args[0], ctx.base);
            }
        }
        if kind.is("term-_") {
            let args = stx.node("term-_", 2)?;
            let start = self.atom(&args[0], "-", ctx.base)?;
            let role = if args[1].is("term-_") {
                Role::Attached
            } else {
                Role::Tight
            };
            self.term_after(&args[1], ctx, role)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.hole") {
            return self.atom(&stx.node("Lean.Parser.Term.hole", 1)?[0], "_", ctx.base);
        }
        if kind.is("Lean.Parser.Term.dotIdent") {
            let args = stx.node("Lean.Parser.Term.dotIdent", 2)?;
            let start = self.atom(&args[0], ".", ctx.base)?;
            let ident = self.ident(&args[1], ctx.base)?;
            self.mark(ident, Role::Tight, ctx.base);
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.cdot") {
            let args = stx.node("Lean.Parser.Term.cdot", 2)?;
            let hygiene = args[1].node("hygieneInfo", 1)?;
            if !matches!(&hygiene[0], Syntax::Ident { raw, .. } if raw.is_empty()) {
                return Err(hygiene[0].unsupported());
            }
            return match &args[0] {
                Syntax::Atom(text) if text == "·" || text == "." => {
                    self.atom(&args[0], text, ctx.base)
                }
                _ => Err(args[0].unsupported()),
            };
        }
        if kind.is("Lean.Parser.Term.quotedName") {
            let args = stx.node("Lean.Parser.Term.quotedName", 1)?;
            return self.token(&args[0].node("name", 1)?[0], ctx.base);
        }
        for (name, symbol, role) in [
            ("term!_", "!", Role::Tight),
            ("term¬_", "¬", Role::Attached),
        ] {
            if kind.is(name) {
                let args = stx.node(name, 2)?;
                let start = self.atom(&args[0], symbol, ctx.base)?;
                self.term_after(&args[1], ctx, role)?;
                return Ok(start);
            }
        }
        if kind.is("term∃_,_") || kind.is("termExists_,_") {
            let args = stx.node(
                if kind.is("term∃_,_") {
                    "term∃_,_"
                } else {
                    "termExists_,_"
                },
                4,
            )?;
            let start = self.token(&args[0], ctx.base)?;
            self.grammar(&args[1], ctx)?;
            self.tight_atom(&args[2], ",", ctx.base)?;
            self.term_after(&args[3], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if kind.is("term{_:_//_}") {
            let args = stx.node("term{_:_//_}", 6)?;
            let start = self.atom(&args[0], "{", ctx.base)?;
            let name = self.binder_name(&args[1], ctx.base)?;
            self.mark(name, Role::Tight, ctx.base);
            if let [colon, ty] = args[2].list()? {
                self.atom(colon, ":", ctx.base)?;
                self.term_after(ty, ctx, ctx.continuation())?;
            } else {
                args[2].empty()?;
            }
            self.atom(&args[3], "//", ctx.base)?;
            self.term_after(&args[4], ctx, ctx.continuation())?;
            self.tight_atom(&args[5], "}", ctx.base)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.subst") {
            let args = stx.node("Lean.Parser.Term.subst", 3)?;
            let start = self.term(&args[0], ctx)?;
            self.atom(&args[1], "▸", ctx.base)?;
            self.grammar(&args[2], ctx)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.nomatch") {
            let args = stx.node("Lean.Parser.Term.nomatch", 2)?;
            let start = self.atom(&args[0], "nomatch", ctx.base)?;
            self.term_list(&args[1], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.show") {
            let args = stx.node("Lean.Parser.Term.show", 3)?;
            let start = self.atom(&args[0], "show", ctx.base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            self.show_rhs(&args[2], ctx)?;
            return Ok(start);
        }
        if kind.is("Lean.Json.termJson%_") {
            let args = stx.node("Lean.Json.termJson%_", 2)?;
            let start = self.atom(&args[0], "json%", ctx.base)?;
            self.json(&args[1], ctx)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.namedPattern") {
            let args = stx.node("Lean.Parser.Term.namedPattern", 4)?;
            let start = self.ident(&args[0], ctx.base)?;
            self.tight_atom(&args[1], "@", ctx.base)?;
            if let [proof_name, colon] = args[2].list()? {
                let name = self.ident(proof_name, ctx.base)?;
                self.mark(name, Role::Tight, ctx.base);
                self.tight_atom(colon, ":", ctx.base)?;
            } else {
                args[2].empty()?;
            }
            self.term_after(&args[3], ctx, Role::Tight)?;
            return Ok(start);
        }
        if kind.is("Lean.term_Matches_|") {
            let args = stx.node("Lean.term_Matches_|", 3)?;
            let start = self.term(&args[0], ctx)?;
            self.atom(&args[1], "matches", ctx.base)?;
            for pattern in args[2].list()? {
                if matches!(pattern, Syntax::Atom(text) if text == "|") {
                    self.atom(pattern, "|", ctx.base)?;
                } else {
                    self.term_after(pattern, ctx, ctx.continuation())?;
                }
            }
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.nestedAction") {
            let args = stx.node("Lean.Parser.Term.nestedAction", 2)?;
            let start = self.token(&args[0], ctx.base)?;
            if Self::is_block_do_elem(&args[1]) {
                let base = ctx.base + 2;
                let action = self.do_element(&args[1], Context::body(base))?;
                self.mark(action, Role::Block(ctx.base), base);
            } else {
                let action = self.do_element(&args[1], ctx)?;
                self.mark(action, ctx.continuation(), ctx.base);
            }
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.termUnless") {
            let args = stx.node("Lean.Parser.Term.termUnless", 4)?;
            let start = self.atom(&args[0], "unless", ctx.base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            self.atom(&args[2], "do", ctx.base)?;
            self.do_sequence(&args[3], ctx.base)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.nofun") {
            return self.atom(
                &stx.node("Lean.Parser.Term.nofun", 1)?[0],
                "nofun",
                ctx.base,
            );
        }
        if kind.is("Lean.Parser.Term.ellipsis") {
            return self.atom(
                &stx.node("Lean.Parser.Term.ellipsis", 1)?[0],
                "..",
                ctx.base,
            );
        }
        if kind.is("term‹_›") {
            let args = stx.node("term‹_›", 3)?;
            let start = self.atom(&args[0], "‹", ctx.base)?;
            self.term_after(&args[1], ctx, Role::Tight)?;
            self.tight_atom(&args[2], "›", ctx.base)?;
            return Ok(start);
        }
        for (name, keyword) in [
            ("Lean.Parser.Term.borrowed", "@&"),
            ("Lean.Parser.Term.explicit", "@"),
        ] {
            if kind.is(name) {
                let args = stx.node(name, 2)?;
                let start = self.atom(&args[0], keyword, ctx.base)?;
                let role = if keyword == "@" {
                    Role::Tight
                } else {
                    ctx.continuation()
                };
                self.term_after(&args[1], ctx, role)?;
                return Ok(start);
            }
        }
        for (name, keyword) in [("Lean.term∀__,_", "∀"), ("Lean.term∃__,_", "∃")] {
            if kind.is(name) {
                let args = stx.node(name, 5)?;
                let start = self.atom(&args[0], keyword, ctx.base)?;
                let binder = args[1].node("Lean.binderIdent", 1)?;
                self.binder_name(&binder[0], ctx.base)?;
                self.bundled_category("binderPred", &args[2], ctx, true)?;
                self.tight_atom(&args[3], ",", ctx.base)?;
                self.term_after(&args[4], ctx, ctx.continuation())?;
                return Ok(start);
            }
        }
        if kind.is("Lean.Parser.Term.syntheticHole") {
            let args = stx.node("Lean.Parser.Term.syntheticHole", 2)?;
            let start = self.atom(&args[0], "?", ctx.base)?;
            let name = match &args[1] {
                Syntax::Ident { .. } => self.ident(&args[1], ctx.base)?,
                _ => self.atom(&args[1], "_", ctx.base)?,
            };
            self.mark(name, Role::Tight, ctx.base);
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.forall") {
            let args = stx.node("Lean.Parser.Term.forall", 5)?;
            let start = self.token(&args[0], ctx.base)?;
            for binder in args[1].list()? {
                let index = self.binder(binder, ctx)?;
                self.mark(index, ctx.continuation(), ctx.base);
            }
            self.optional_type(&args[2], ctx)?;
            self.tight_atom(&args[3], ",", ctx.base)?;
            self.term_after(&args[4], ctx, ctx.continuation())?;
            return Ok(start);
        }
        for (name, open, close) in [
            ("term[_]", "[", "]"),
            ("term{_}", "{", "}"),
            ("term#[_,]", "#[", "]"),
            ("Lean.Parser.Term.anonymousCtor", "⟨", "⟩"),
            ("Lean.Parser.Term.tuple", "(", ")"),
        ] {
            if kind.is(name) {
                let args = stx.node(name, 3)?;
                let start = if open == "(" {
                    self.left_paren(&args[0], ctx.base)?
                } else {
                    self.atom(&args[0], open, ctx.base)?
                };
                self.term_list(&args[1], ctx, Role::Tight)?;
                self.tight_atom(&args[2], close, ctx.base)?;
                return Ok(start);
            }
            for (name, terms, count) in [
                ("Std.Legacy.Range.term[:_]", 0, 4),
                ("Std.Legacy.Range.term[_:_]", 1, 5),
                ("Std.Legacy.Range.term[:_:_]", 0, 6),
                ("Std.Legacy.Range.term[_:_:_]", 1, 7),
            ] {
                if kind.is(name) {
                    let args = stx.node(name, count)?;
                    let start = self.atom(&args[0], "[", ctx.base)?;
                    if terms == 1 {
                        self.term_after(&args[1], ctx, Role::Tight)?;
                    }
                    for pair in args[1 + terms..count - 1].as_chunks::<2>().0 {
                        self.tight_atom(&pair[0], ":", ctx.base)?;
                        self.term_after(&pair[1], ctx, Role::Tight)?;
                    }
                    self.tight_atom(&args[count - 1], "]", ctx.base)?;
                    return Ok(start);
                }
            }
        }
        if kind.is("Lean.Parser.Term.namedArgument") {
            let args = stx.node("Lean.Parser.Term.namedArgument", 5)?;
            let start = self.atom(&args[0], "(", ctx.base)?;
            let name = self.ident(&args[1], ctx.base)?;
            self.mark(name, Role::Tight, ctx.base);
            self.atom(&args[2], ":=", ctx.base)?;
            self.term_after(&args[3], ctx, ctx.continuation())?;
            self.tight_atom(&args[4], ")", ctx.base)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.proj") || kind.is("Lean.Parser.Term.pipeProj") {
            let pipe = kind.is("Lean.Parser.Term.pipeProj");
            let args = if pipe {
                stx.node("Lean.Parser.Term.pipeProj", 5)?
            } else {
                stx.node("Lean.Parser.Term.proj", 3)?
            };
            let start = self.term(&args[0], ctx)?;
            if pipe {
                self.atom(&args[1], "|>.", ctx.base)?;
            } else {
                self.tight_atom(&args[1], ".", ctx.base)?;
            }
            let field = if args[2].is("fieldIdx") {
                self.token(&args[2].node("fieldIdx", 1)?[0], ctx.base)?
            } else {
                self.ident(&args[2], ctx.base)?
            };
            self.mark(field, Role::Tight, ctx.base);
            if pipe {
                if !args[3].list()?.is_empty() {
                    self.universe_arguments(args[3].node("null", 3)?, ctx)?;
                }
                for arg in args[4].list()? {
                    self.term_after(arg, ctx, ctx.continuation())?;
                }
            }
            return Ok(start);
        }
        for (name, suffix) in [
            ("term__[_]", None),
            ("term__[_]_?", Some("?")),
            ("term__[_]_!", Some("!")),
        ] {
            if kind.is(name) {
                let args = stx.node(name, if suffix.is_some() { 7 } else { 4 })?;
                let start = self.term(&args[0], ctx)?;
                let index = if suffix.is_some() {
                    args[1].node("group", 0)?;
                    args[5].node("group", 0)?;
                    2
                } else {
                    1
                };
                self.tight_atom(&args[index], "[", ctx.base)?;
                self.term_after(&args[index + 1], ctx, Role::Tight)?;
                self.tight_atom(&args[index + 2], "]", ctx.base)?;
                if let Some(suffix) = suffix {
                    self.tight_atom(&args[6], suffix, ctx.base)?;
                }
                return Ok(start);
            }
        }
        if kind.is("Lean.Parser.Term.explicitUniv") {
            let args = stx.node("Lean.Parser.Term.explicitUniv", 4)?;
            let start = self.ident(&args[0], ctx.base)?;
            self.universe_arguments(&args[1..], ctx)?;
            return Ok(start);
        }
        if kind.is("term__[_]'_") {
            let args = stx.node("term__[_]'_", 5)?;
            let start = self.term(&args[0], ctx)?;
            self.tight_atom(&args[1], "[", ctx.base)?;
            self.term_after(&args[2], ctx, Role::Tight)?;
            self.tight_atom(&args[3], "]'", ctx.base)?;
            self.term_after(&args[4], ctx, Role::Tight)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.structInst") {
            return self.record(stx, ctx);
        }
        if kind.is("Lean.Parser.Term.do") {
            let args = stx.node("Lean.Parser.Term.do", 2)?;
            let start = self.atom(&args[0], "do", ctx.base)?;
            self.do_sequence(&args[1], ctx.base)?;
            return Ok(start);
        }
        if kind.is("Lean.calc") {
            return self.calc(stx, ctx);
        }
        if kind.is("Lean.Parser.Term.typeAscription") {
            let args = stx.node("Lean.Parser.Term.typeAscription", 5)?;
            let start = self.left_paren(&args[0], ctx.base)?;
            if Self::is_block_binding(&args[1])? {
                let base = ctx.base + 2;
                let inner = self.term(&args[1], Context::body(base))?;
                self.mark(inner, Role::Block(ctx.base), base);
            } else {
                self.term_after(&args[1], ctx, Role::Tight)?;
            }
            self.atom(&args[2], ":", ctx.base)?;
            if let [ty] = args[3].list()? {
                self.term_after(ty, ctx, ctx.continuation())?;
            } else {
                args[3].empty()?;
            }
            let close = self.atom(&args[4], ")", ctx.base)?;
            self.mark(close, Role::Tight, ctx.base);
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.fun") {
            let args = stx.node("Lean.Parser.Term.fun", 2)?;
            let start = self.token(&args[0], ctx.base)?;
            if args[1].is("Lean.Parser.Term.matchAlts") {
                self.match_alternatives(&args[1], ctx.base)?;
                return Ok(start);
            }
            let body = args[1].node("Lean.Parser.Term.basicFun", 4)?;
            for binder in body[0].list()? {
                if binder.is("Lean.Parser.Term.explicitBinder")
                    || binder.is("Lean.Parser.Term.implicitBinder")
                    || binder.is("Lean.Parser.Term.strictImplicitBinder")
                    || binder.is("Lean.Parser.Term.instBinder")
                {
                    let index = self.binder(binder, ctx)?;
                    self.mark(index, ctx.continuation(), ctx.base);
                } else {
                    self.term_after(binder, ctx, ctx.continuation())?;
                }
            }
            self.optional_type(&body[1], ctx)?;
            self.token(&body[2], ctx.base)?;
            self.term_after(&body[3], ctx, ctx.continuation())?;
            return Ok(start);
        }
        for (binding_kind, keyword) in [
            ("Lean.Parser.Term.let", "let"),
            ("Lean.Parser.Term.have", "have"),
            ("Lean.Parser.Term.haveI", "haveI"),
            ("Lean.Parser.Term.letI", "letI"),
        ] {
            if kind.is(binding_kind) {
                let args = stx.node(binding_kind, 5)?;
                let start = self.atom(&args[0], keyword, ctx.base)?;
                self.empty_config(&args[1])?;
                self.let_declaration(&args[2], ctx)?;
                let role = if matches!(&args[3], Syntax::Atom(text) if text == ";") {
                    let separator = self.atom(&args[3], ";", ctx.base)?;
                    self.mark(separator, Role::Tight, ctx.base);
                    if Self::is_block_binding(&args[4])? {
                        Role::Peer(ctx.base)
                    } else {
                        ctx.continuation()
                    }
                } else {
                    args[3].empty()?;
                    Role::Peer(ctx.base)
                };
                self.term_after(&args[4], ctx, role)?;
                return Ok(start);
            }
        }
        if kind.is("Lean.Parser.Term.letrec") {
            let args = stx.node("Lean.Parser.Term.letrec", 4)?;
            let keywords = args[0].node("group", 2)?;
            let start = self.atom(&keywords[0], "let", ctx.base)?;
            self.atom(&keywords[1], "rec", ctx.base)?;
            let decls = args[1].node("Lean.Parser.Term.letRecDecls", 1)?;
            let mut first = true;
            for item in decls[0].list()? {
                if matches!(item, Syntax::Atom(text) if text == ",") {
                    self.tight_atom(item, ",", ctx.base)?;
                    continue;
                }
                let item_start = self.let_rec_decl(item, ctx)?;
                if !first {
                    self.mark(item_start, Role::Peer(ctx.base), ctx.base);
                }
                first = false;
            }
            let role = if matches!(&args[2], Syntax::Atom(text) if text == ";") {
                let separator = self.atom(&args[2], ";", ctx.base)?;
                self.mark(separator, Role::Tight, ctx.base);
                if Self::is_block_binding(&args[3])? {
                    Role::Peer(ctx.base)
                } else {
                    ctx.continuation()
                }
            } else {
                args[2].empty()?;
                Role::Peer(ctx.base)
            };
            self.term_after(&args[3], ctx, role)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.suffices") {
            let args = stx.node("Lean.Parser.Term.suffices", 4)?;
            let start = self.atom(&args[0], "suffices", ctx.base)?;
            self.suffices_decl(&args[1], ctx)?;
            let role = if matches!(&args[2], Syntax::Atom(text) if text == ";") {
                let separator = self.atom(&args[2], ";", ctx.base)?;
                self.mark(separator, Role::Tight, ctx.base);
                if Self::is_block_binding(&args[3])? {
                    Role::Peer(ctx.base)
                } else {
                    ctx.continuation()
                }
            } else {
                args[2].empty()?;
                Role::Peer(ctx.base)
            };
            self.term_after(&args[3], ctx, role)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.inferInstanceAs") {
            let start = match children.as_slice() {
                [kw, target] => {
                    let start = self.atom(kw, "inferInstanceAs", ctx.base)?;
                    self.term_after(target, ctx, ctx.continuation())?;
                    start
                }
                [kw, op, target] if matches!(op, Syntax::Atom(text) if text == "$" || text == "<|") =>
                {
                    let start = self.atom(kw, "inferInstanceAs", ctx.base)?;
                    self.token(op, ctx.base)?;
                    self.term_after(target, ctx, ctx.continuation())?;
                    start
                }
                _ => return Err(stx.unsupported()),
            };
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.noindex") {
            let args = stx.node("Lean.Parser.Term.noindex", 2)?;
            let start = self.atom(&args[0], "no_index", ctx.base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.termReturn") {
            let args = stx.node("Lean.Parser.Term.termReturn", 2)?;
            let start = self.atom(&args[0], "return", ctx.base)?;
            if let [value] = args[1].list()? {
                self.term_after(value, ctx, Role::Attached)?;
            } else {
                args[1].empty()?;
            }
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.panic") {
            let args = stx.node("Lean.Parser.Term.panic", 2)?;
            let start = self.atom(&args[0], "panic!", ctx.base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if kind.is("termIfLet") {
            let args = stx.node("termIfLet", 9)?;
            let start = self.atom(&args[0], "if", ctx.base)?;
            self.atom(&args[1], "let", ctx.base)?;
            let discr_ctx = Context::body(ctx.base + 2);
            self.term_after(&args[2], discr_ctx, discr_ctx.continuation())?;
            self.atom(&args[3], ":=", discr_ctx.base)?;
            self.term_after(&args[4], discr_ctx, discr_ctx.continuation())?;
            self.atom(&args[5], "then", ctx.base)?;
            self.term_after(&args[6], ctx, ctx.continuation())?;
            let otherwise = self.atom(&args[7], "else", ctx.base)?;
            let else_role = if Self::contains_indented_block(&args[6]) {
                Role::Peer(ctx.base)
            } else {
                ctx.continuation()
            };
            self.mark(otherwise, else_role, ctx.base);
            self.term_after(&args[8], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if kind.is("termIfThenElse") || kind.is("termDepIfThenElse") {
            let dependent = kind.is("termDepIfThenElse");
            let args = if dependent {
                stx.node("termDepIfThenElse", 8)?
            } else {
                stx.node("termIfThenElse", 6)?
            };
            let start = self.atom(&args[0], "if", ctx.base)?;
            let condition = if dependent {
                self.binder_name(&args[1].node("Lean.binderIdent", 1)?[0], ctx.base)?;
                self.atom(&args[2], ":", ctx.base)?;
                3
            } else {
                1
            };
            self.term_after(&args[condition], ctx, ctx.continuation())?;
            self.atom(&args[condition + 1], "then", ctx.base)?;
            self.term_after(&args[condition + 2], ctx, ctx.continuation())?;
            let otherwise = self.atom(&args[condition + 3], "else", ctx.base)?;
            let else_role = if Self::contains_indented_block(&args[condition + 2]) {
                Role::Peer(ctx.base)
            } else {
                ctx.continuation()
            };
            self.mark(otherwise, else_role, ctx.base);
            self.term_after(&args[condition + 4], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.match") {
            let args = stx.node("Lean.Parser.Term.match", 6)?;
            let start = self.atom(&args[0], "match", ctx.base)?;
            self.match_optional_param(&args[1], "Lean.Parser.Term.generalizingParam", ctx)?;
            self.match_optional_param(&args[2], "Lean.Parser.Term.motive", ctx)?;
            self.match_discriminants(&args[3], ctx)?;
            self.atom(&args[4], "with", ctx.base)?;
            self.match_alternatives(&args[5], ctx.base)?;
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.paren") {
            let args = stx.node("Lean.Parser.Term.paren", 3)?;
            let open = args[0].node("Lean.Parser.Term.hygienicLParen", 2)?;
            let hygiene = open[1].node("hygieneInfo", 1)?;
            if !matches!(&hygiene[0], Syntax::Ident { raw, .. } if raw.is_empty()) {
                return Err(hygiene[0].unsupported());
            }
            let start = self.atom(&open[0], "(", ctx.base)?;
            if Self::is_block_binding(&args[1])? {
                let base = ctx.base + 2;
                let inner = self.term(&args[1], Context::body(base))?;
                self.mark(inner, Role::Block(ctx.base), base);
            } else {
                self.term_after(&args[1], ctx, Role::Tight)?;
            }
            let close = self.atom(&args[2], ")", ctx.base)?;
            self.mark(close, Role::Tight, ctx.base);
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.app") {
            let args = stx.node("Lean.Parser.Term.app", 2)?;
            let start = self.term(&args[0], ctx)?;
            let arguments = args[1].list()?;
            if arguments.is_empty() {
                return Err(stx.unsupported());
            }
            for argument in arguments {
                self.term_after(argument, ctx, ctx.continuation())?;
            }
            return Ok(start);
        }
        if kind.is("Lean.Parser.Term.arrow") || kind.is("Lean.Parser.Term.depArrow") {
            let dependent = kind.is("Lean.Parser.Term.depArrow");
            let args = stx.node(
                if dependent {
                    "Lean.Parser.Term.depArrow"
                } else {
                    "Lean.Parser.Term.arrow"
                },
                3,
            )?;
            let start = if dependent {
                self.binder(&args[0], ctx)?
            } else {
                self.term(&args[0], ctx)?
            };
            if !matches!(&args[1], Syntax::Atom(value) if value == "→" || value == "->") {
                return Err(args[1].unsupported());
            }
            self.token(&args[1], ctx.base)?;
            self.term_after(&args[2], ctx, ctx.continuation())?;
            return Ok(start);
        }
        for (name, keyword) in [
            ("Lean.Parser.Term.type", "Type"),
            ("Lean.Parser.Term.sort", "Sort"),
        ] {
            if kind.is(name) {
                let args = stx.node(name, 2)?;
                let start = self.atom(&args[0], keyword, ctx.base)?;
                if let [level] = args[1].list()? {
                    self.level(level, ctx)?;
                } else {
                    args[1].empty()?;
                }
                return Ok(start);
            }
        }
        if kind.is("Lean.Parser.Term.prop") {
            return self.atom(&stx.node("Lean.Parser.Term.prop", 1)?[0], "Prop", ctx.base);
        }
        if kind.is("Lean.Parser.Term.byTactic") || kind.is("Lean.Parser.Term.byTactic'") {
            let args = stx.node(
                if kind.is("Lean.Parser.Term.byTactic") {
                    "Lean.Parser.Term.byTactic"
                } else {
                    "Lean.Parser.Term.byTactic'"
                },
                2,
            )?;
            let start = self.atom(&args[0], "by", ctx.base)?;
            self.tactic_sequence(&args[1], ctx.base)?;
            return Ok(start);
        }
        self.bundled_category("term", stx, ctx, true)
    }

    fn interpolated_str(&mut self, stx: &Syntax, ctx: Context, first_role: Role) -> Result<usize> {
        let Syntax::Node { kind, children } = stx else {
            return Err(stx.unsupported());
        };
        if !kind.is("interpolatedStrKind") || children.is_empty() || children.len() % 2 == 0 {
            return Err(stx.unsupported());
        }
        let start = self.boundaries.len();
        for (i, part) in children.iter().enumerate() {
            if i % 2 == 0 {
                let literal = part.node("interpolatedStrLitKind", 1)?;
                let index = self.token(&literal[0], ctx.base)?;
                self.mark(
                    index,
                    if i == 0 { first_role } else { Role::Tight },
                    ctx.base,
                );
            } else {
                self.term_after(part, ctx, Role::Tight)?;
            }
        }
        Ok(start)
    }

    /// Assigns roles to a syntax node belonging to a bundled grammar category
    /// by matching its children against the parser skeleton in `lean.grammar`.
    fn bundled_category(
        &mut self,
        category: &str,
        stx: &Syntax,
        ctx: Context,
        allow_flow: bool,
    ) -> Result<usize> {
        if matches!(category, "prio" | "prec") && stx.is("num") {
            let args = stx.node("num", 1)?;
            return self.token(&args[0], ctx.base);
        }
        if category == "stx" && stx.is("Lean.Parser.Syntax.nonReserved") {
            let args = stx.node("Lean.Parser.Syntax.nonReserved", 2)?;
            let start = self.atom(&args[0], "&", ctx.base)?;
            let lit = self.token(&args[1].node("str", 1)?[0], ctx.base)?;
            self.mark(lit, Role::Tight, ctx.base);
            return Ok(start);
        }
        let Syntax::Node { kind, children } = stx else {
            return Err(stx.unsupported());
        };
        let kind_name = kind.to_string();
        let Some((trailing, body)) = self.grammar.category_body(category, &kind_name) else {
            return Err(stx.unsupported());
        };
        let start = self.boundaries.len();
        let mut state = GapState::new(allow_flow);
        let at = if trailing {
            if children.is_empty() {
                return Err(stx.unsupported());
            }
            if category == "term" {
                self.term(&children[0], ctx)?;
            } else {
                self.bundled_category(category, &children[0], ctx, allow_flow)?;
            }
            state.after_value();
            if matches!(body, Body::Sym(text) | Body::NonReserved(text) if text == "⁻¹")
                || (category == "stx"
                    && matches!(
                        body,
                        Body::Sym(text)
                            if matches!(text.as_str(), "*" | "+" | ",*" | ",*,?" | ",+" | ",+,?")
                                || (text == "?"
                                    && matches!(
                                        &children[0],
                                        Syntax::Node { kind, .. }
                                            if kind.is("Lean.Parser.Syntax.paren")
                                                || kind.is("Lean.Parser.Syntax.atom")
                                                || kind.is("Lean.Parser.Syntax.nonReserved")
                                                || kind.is("Lean.Parser.Syntax.unary")
                                                || kind.is("Lean.Parser.Syntax.binary")
                                                || kind.is("Lean.Parser.Syntax.sepBy")
                                                || kind.is("Lean.Parser.Syntax.sepBy1")
                                                || kind.is("Lean.Parser.Syntax.unicodeAtom")
                                    ))
                    ))
            {
                state.tight_next = true;
            }
            1
        } else {
            0
        };
        match self.walk_body(body, children, at, ctx, &mut state, 0) {
            Ok(end) if end == children.len() => Ok(start),
            _ => {
                self.boundaries.truncate(start);
                Err(stx.unsupported())
            }
        }
    }

    fn walk_seq(
        &mut self,
        items: &[Body],
        nodes: &[Syntax],
        at: usize,
        ctx: Context,
        state: &mut GapState,
        depth: usize,
    ) -> Result<usize> {
        let [first, rest @ ..] = items else {
            return Ok(at);
        };
        if let Body::Alt(branches) = first {
            let saved_len = self.boundaries.len();
            let saved_state = *state;
            for branch in branches {
                if let Ok(mid) = self.walk_body(branch, nodes, at, ctx, state, depth + 1)
                    && let Ok(end) = self.walk_seq(rest, nodes, mid, ctx, state, depth)
                {
                    return Ok(end);
                }
                self.boundaries.truncate(saved_len);
                *state = saved_state;
            }
            return Err(Error::new(
                ErrorKind::Unsupported,
                "no grammar alternative matched",
            ));
        }
        let mid = self.walk_body(first, nodes, at, ctx, state, depth)?;
        self.walk_seq(rest, nodes, mid, ctx, state, depth)
    }

    fn walk_iteration(
        &mut self,
        body: &Body,
        child: &Syntax,
        ctx: Context,
        state: &mut GapState,
        depth: usize,
    ) -> Result<()> {
        let saved_len = self.boundaries.len();
        let saved_state = *state;
        if matches!(
            self.walk_body(body, std::slice::from_ref(child), 0, ctx, state, depth + 1),
            Ok(1)
        ) {
            return Ok(());
        }
        self.boundaries.truncate(saved_len);
        *state = saved_state;
        if let Ok(group) = child.list()
            && group.len() != 1
            && self
                .walk_body(body, group, 0, ctx, state, depth + 1)
                .is_ok_and(|end| end == group.len())
        {
            return Ok(());
        }
        self.boundaries.truncate(saved_len);
        *state = saved_state;
        Err(child.unsupported())
    }

    fn walk_body(
        &mut self,
        body: &Body,
        nodes: &[Syntax],
        at: usize,
        ctx: Context,
        state: &mut GapState,
        depth: usize,
    ) -> Result<usize> {
        if depth > 64 {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "grammar skeleton recursion limit",
            ));
        }
        match body {
            Body::Seq(items) => self.walk_seq(items, nodes, at, ctx, state, depth),
            Body::Alt(branches) => {
                let saved_len = self.boundaries.len();
                let saved_state = *state;
                for branch in branches {
                    if let Ok(end) = self.walk_body(branch, nodes, at, ctx, state, depth + 1) {
                        return Ok(end);
                    }
                    self.boundaries.truncate(saved_len);
                    *state = saved_state;
                }
                Err(Error::new(
                    ErrorKind::Unsupported,
                    "no grammar alternative matched",
                ))
            }
            Body::Opt(inner) => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing optional node"))?;
                let children = stx.list()?;
                if children.is_empty() {
                    return Ok(at + 1);
                }
                let end = self.walk_body(inner, children, 0, ctx, state, depth + 1)?;
                if end != children.len() {
                    return Err(stx.unsupported());
                }
                Ok(at + 1)
            }
            Body::Many(inner) | Body::Many1(inner) => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing repetition node"))?;
                let children = stx.list()?;
                if matches!(body, Body::Many1(_)) && children.is_empty() {
                    return Err(stx.unsupported());
                }
                if Self::starts_with_col_ge(inner) {
                    let item_ctx = Context::body(ctx.base + 2);
                    for (idx, child) in children.iter().enumerate() {
                        let item_start = self.boundaries.len();
                        let mut item_state = GapState::new(state.allow_flow);
                        self.walk_iteration(inner, child, item_ctx, &mut item_state, depth)?;
                        if self.boundaries.len() > item_start {
                            self.block_row(item_start, ctx.base, idx == 0);
                            state.after_value();
                        }
                    }
                } else {
                    for child in children {
                        self.walk_iteration(inner, child, ctx, state, depth)?;
                    }
                }
                Ok(at + 1)
            }
            Body::SepBy {
                item,
                separator,
                allow_trailing,
                nonempty,
            } => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing list node"))?;
                let children = stx.list()?;
                if *nonempty && children.is_empty() {
                    return Err(stx.unsupported());
                }
                if !allow_trailing && !children.is_empty() && children.len() % 2 == 0 {
                    return Err(stx.unsupported());
                }
                for (index, child) in children.iter().enumerate() {
                    let part = if index % 2 == 0 { item } else { separator };
                    self.walk_iteration(part, child, ctx, state, depth)?;
                }
                Ok(at + 1)
            }
            Body::Node(expected, inner) | Body::Lead(expected, _, inner) => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing syntax node"))?;
                let Syntax::Node { kind, children } = stx else {
                    return Err(stx.unsupported());
                };
                if !kind.is(expected) {
                    return Err(stx.unsupported());
                }
                if expected == "Lean.Parser.Term.matchExprAlts" {
                    self.match_expr_alts(stx, ctx, inner)?;
                    state.after_value();
                    return Ok(at + 1);
                }
                let end = self.walk_body(inner, children, 0, ctx, state, depth + 1)?;
                if end != children.len() {
                    return Err(stx.unsupported());
                }
                Ok(at + 1)
            }
            Body::Sym(expected) | Body::NonReserved(expected) | Body::RawCh(expected) => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing symbol"))?;
                let Syntax::Atom(actual) = stx else {
                    return Err(stx.unsupported());
                };
                if actual != expected {
                    return Err(stx.unsupported());
                }
                let index = self.token(stx, ctx.base)?;
                state.mark_token(self, index, ctx, GapState::is_close_or_punct(actual));
                state.after_atom(actual);
                if matches!(body, Body::RawCh(_)) {
                    state.tight_next = true;
                    state.flow_next = false;
                }
                Ok(at + 1)
            }
            Body::Unicode(primary, ascii) => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing unicode symbol"))?;
                let Syntax::Atom(actual) = stx else {
                    return Err(stx.unsupported());
                };
                if actual != primary && actual != ascii {
                    return Err(stx.unsupported());
                }
                let index = self.token(stx, ctx.base)?;
                state.mark_token(self, index, ctx, GapState::is_close_or_punct(actual));
                state.after_atom(actual);
                Ok(at + 1)
            }
            Body::Tok(token_kind) => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing token"))?;
                match token_kind {
                    TokenKind::Ident | TokenKind::RawIdent => {
                        let Syntax::Ident { raw, .. } = stx else {
                            return Err(stx.unsupported());
                        };
                        if !raw.is_empty() {
                            let index = self.token(stx, ctx.base)?;
                            state.mark_token(self, index, ctx, false);
                            state.after_value();
                        }
                        Ok(at + 1)
                    }
                    TokenKind::HygieneInfo => {
                        let hygiene = stx.node("hygieneInfo", 1)?;
                        if !matches!(&hygiene[0], Syntax::Ident { raw, .. } if raw.is_empty()) {
                            return Err(stx.unsupported());
                        }
                        Ok(at + 1)
                    }
                    _ => {
                        let name = literal_kind(*token_kind).ok_or_else(|| stx.unsupported())?;
                        let args = stx.node(name, 1)?;
                        let index = self.token(&args[0], ctx.base)?;
                        state.mark_token(self, index, ctx, false);
                        state.after_value();
                        Ok(at + 1)
                    }
                }
            }
            Body::InterpolatedStr(_) => {
                let stx = nodes.get(at).ok_or_else(|| {
                    Error::new(ErrorKind::Unsupported, "missing interpolated string")
                })?;
                let first_role = if state.first {
                    Role::Attached
                } else if state.tight_next {
                    Role::Tight
                } else if state.flow_next {
                    ctx.continuation()
                } else {
                    Role::Attached
                };
                self.interpolated_str(stx, ctx, first_role)?;
                state.after_value();
                Ok(at + 1)
            }
            Body::Cat(category, _) => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing category node"))?;
                let start = self.boundaries.len();
                let mut block_marked = false;
                match category.as_str() {
                    "term" => {
                        if !state.first
                            && !state.tight_next
                            && !state.peer_next
                            && !state.doc_next
                            && Self::is_block_binding(stx)?
                        {
                            let base = ctx.base + 2;
                            self.term(stx, Context::body(base))?;
                            if self.boundaries.len() > start {
                                self.mark(start, Role::Block(ctx.base), base);
                                block_marked = true;
                            }
                        } else {
                            self.term(stx, ctx)?;
                        }
                    }
                    "tactic" => {
                        self.tactic(stx, ctx.base)?;
                    }
                    "doElem" => {
                        self.do_element(stx, ctx)?;
                    }
                    "level" => {
                        self.level(stx, ctx)?;
                    }
                    "command" => {
                        self.command(stx)?;
                    }
                    "json" => {
                        self.json(stx, ctx)?;
                    }
                    "attr" => {
                        self.bundled_category("attr", stx, ctx, false)?;
                    }
                    _ => {
                        self.bundled_category(category, stx, ctx, state.allow_flow)?;
                    }
                }
                if self.boundaries.len() > start {
                    if !block_marked {
                        state.mark_token(self, start, ctx, false);
                    }
                    state.after_value();
                    if category == "stx" && state.allow_flow {
                        state.flow_next = true;
                    }
                }
                Ok(at + 1)
            }
            Body::Ref(name) => match name.as_str() {
                "Lean.Parser.Term.doSeq" | "Lean.Parser.Term.doSeqIndent" => {
                    let stx = nodes
                        .get(at)
                        .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing do sequence"))?;
                    self.do_sequence(stx, ctx.base)?;
                    state.after_value();
                    Ok(at + 1)
                }
                "Lean.Parser.Tactic.tacticSeq" | "Lean.Parser.Tactic.tacticSeqIndentGt" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing tactic sequence")
                    })?;
                    self.tactic_sequence(stx, ctx.base)?;
                    state.after_value();
                    Ok(at + 1)
                }
                "Lean.Parser.Tactic.Conv.convSeq" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing conv sequence")
                    })?;
                    self.conv_sequence(stx, ctx.base)?;
                    state.after_value();
                    Ok(at + 1)
                }
                "Lean.Parser.Tactic.Grind.grindSeq" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing grind sequence")
                    })?;
                    self.grind_sequence(stx, ctx.base)?;
                    state.after_value();
                    Ok(at + 1)
                }
                "Lean.Parser.Tactic.optConfig" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing tactic config")
                    })?;
                    let start = self.boundaries.len();
                    self.tactic_config(stx, ctx)?;
                    if self.boundaries.len() > start {
                        state.mark_token(self, start, ctx, false);
                        state.after_value();
                    }
                    Ok(at + 1)
                }
                "Lean.Parser.Term.letRecDecls" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing let rec decls")
                    })?;
                    let decls = stx.node("Lean.Parser.Term.letRecDecls", 1)?;
                    let start = self.boundaries.len();
                    let mut first = true;
                    for item in decls[0].list()? {
                        if matches!(item, Syntax::Atom(text) if text == ",") {
                            self.tight_atom(item, ",", ctx.base)?;
                            continue;
                        }
                        let item_start = self.let_rec_decl(item, ctx)?;
                        if !first {
                            self.mark(item_start, Role::Peer(ctx.base), ctx.base);
                        }
                        first = false;
                    }
                    if self.boundaries.len() > start {
                        state.mark_token(self, start, ctx, false);
                        state.after_value();
                    }
                    Ok(at + 1)
                }
                "Lean.Parser.Tactic.location" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing tactic location")
                    })?;
                    let start = self.boundaries.len();
                    self.tactic_location(stx, ctx)?;
                    if self.boundaries.len() > start {
                        state.mark_token(self, start, ctx, false);
                        state.after_value();
                    }
                    Ok(at + 1)
                }
                "Lean.Parser.Command.docComment" => {
                    let stx = nodes
                        .get(at)
                        .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing doc comment"))?;
                    let start =
                        self.documentation(stx, "Lean.Parser.Command.docComment", "/--", ctx.base)?;
                    state.mark_token(self, start, ctx, false);
                    state.after_value();
                    state.doc_next = true;
                    Ok(at + 1)
                }
                "Lean.Parser.semicolonOrLinebreak" => {
                    let stx = nodes
                        .get(at)
                        .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing separator"))?;
                    if matches!(stx, Syntax::Atom(text) if text == ";") {
                        self.tight_atom(stx, ";", ctx.base)?;
                        state.after_atom(";");
                    } else {
                        stx.empty()?;
                        state.after_value();
                        state.peer_next = true;
                    }
                    Ok(at + 1)
                }
                "Lean.Parser.Term.attributes" => {
                    let stx = nodes
                        .get(at)
                        .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing attributes"))?;
                    let start = self.declaration_attributes_at(stx, ctx.base)?;
                    state.mark_token(self, start, ctx, false);
                    state.after_value();
                    Ok(at + 1)
                }
                "Lean.Parser.precedence" => {
                    let stx = nodes
                        .get(at)
                        .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing precedence"))?;
                    let args = stx.node("Lean.Parser.precedence", 2)?;
                    self.tight_atom(&args[0], ":", ctx.base)?;
                    let start = self.boundaries.len();
                    self.bundled_category("prec", &args[1], ctx, false)?;
                    if self.boundaries.len() > start {
                        self.mark(start, Role::Tight, ctx.base);
                    }
                    state.after_value();
                    Ok(at + 1)
                }
                "Lean.Parser.Command.declModifiers"
                | "Lean.Parser.Command.declModifiersF"
                | "Lean.Parser.Command.declModifiersT" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing decl modifiers")
                    })?;
                    let (start, _) = self.decl_modifiers(stx, ctx.base, true)?;
                    if self.boundaries.len() > start {
                        state.mark_token(self, start, ctx, false);
                        state.after_value();
                    }
                    Ok(at + 1)
                }
                "Lean.Parser.Term.bracketedBinder" => {
                    let stx = nodes
                        .get(at)
                        .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing binder"))?;
                    let start = self.binder(stx, ctx)?;
                    state.mark_token(self, start, ctx, false);
                    state.after_value();
                    Ok(at + 1)
                }
                "Lean.explicitBinders"
                | "Lean.bracketedExplicitBinders"
                | "Lean.binderIdent"
                | "Lean.Parser.Term.attrKind"
                | "Lean.Parser.Command.openDecl" => {
                    let stx = nodes.get(at).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, "missing referenced node")
                    })?;
                    let start = self.boundaries.len();
                    self.grammar(stx, ctx)?;
                    if self.boundaries.len() > start {
                        state.mark_token(self, start, ctx, false);
                        state.after_value();
                    }
                    Ok(at + 1)
                }
                _ => {
                    let target = self.grammar.parsers.get(name).ok_or_else(|| {
                        Error::new(ErrorKind::Unsupported, format!("unknown parser ref {name}"))
                    })?;
                    self.walk_body(target, nodes, at, ctx, state, depth + 1)
                }
            },
            Body::Guard(Guard::NoWs) => {
                state.tight_next = true;
                state.flow_next = false;
                Ok(at)
            }
            Body::Guard(Guard::Ws) => {
                state.tight_next = false;
                Ok(at)
            }
            Body::Guard(_)
            | Body::Eps
            | Body::CheckPrec(_)
            | Body::CheckLhsPrec(_)
            | Body::SetLhsPrec(_)
            | Body::Check
            | Body::Lookahead(_)
            | Body::NotFollowedBy(_) => Ok(at),
            Body::PushNone => {
                let stx = nodes
                    .get(at)
                    .ok_or_else(|| Error::new(ErrorKind::Unsupported, "missing empty node"))?;
                stx.empty()?;
                Ok(at + 1)
            }
            Body::Scope(_, inner)
            | Body::Atomic(inner)
            | Body::Forbid(_, inner)
            | Body::Unforbid(inner)
            | Body::Recover(inner) => self.walk_body(inner, nodes, at, ctx, state, depth + 1),
            Body::Trail(..) | Body::Fail | Body::Eoi | Body::Raw | Body::Unknown(_) => Err(
                Error::new(ErrorKind::Unsupported, "unsupported grammar skeleton form"),
            ),
        }
    }

    fn match_expr_alts(&mut self, stx: &Syntax, ctx: Context, _inner: &Body) -> Result<()> {
        let args = stx.node("Lean.Parser.Term.matchExprAlts", 2)?;
        let arm_base = ctx.base + 2;
        let arm_ctx = Context::body(arm_base);
        let pat_body = self
            .grammar
            .parsers
            .get("Lean.Parser.Term.matchExprPat")
            .ok_or_else(|| stx.unsupported())?;
        let mut first = true;
        for alt in args[0].list()? {
            let parts = alt.node("Lean.Parser.Term.matchExprAlt", 4)?;
            let pipe = self.atom(&parts[0], "|", arm_base)?;
            self.block_row(pipe, ctx.base, first);
            first = false;
            let mut state = GapState::new(true);
            state.after_atom("|");
            let end = self.walk_body(
                pat_body,
                std::slice::from_ref(&parts[1]),
                0,
                arm_ctx,
                &mut state,
                0,
            )?;
            if end != 1 {
                return Err(parts[1].unsupported());
            }
            self.atom(&parts[2], "=>", arm_base)?;
            if parts[3].is("Lean.Parser.Term.doSeqIndent")
                || parts[3].is("Lean.Parser.Term.doSeqBracketed")
            {
                self.do_sequence(&parts[3], arm_base)?;
            } else {
                self.term_after(&parts[3], arm_ctx, Role::Flow(arm_base))?;
            }
        }
        let else_alt = args[1].node("Lean.Parser.Term.matchExprElseAlt", 4)?;
        let pipe = self.atom(&else_alt[0], "|", arm_base)?;
        self.block_row(pipe, ctx.base, first);
        self.term_after(&else_alt[1], arm_ctx, Role::Attached)?;
        self.atom(&else_alt[2], "=>", arm_base)?;
        if else_alt[3].is("Lean.Parser.Term.doSeqIndent")
            || else_alt[3].is("Lean.Parser.Term.doSeqBracketed")
        {
            self.do_sequence(&else_alt[3], arm_base)?;
        } else {
            self.term_after(&else_alt[3], arm_ctx, Role::Flow(arm_base))?;
        }
        Ok(())
    }

    fn indented_category_sequence(
        &mut self,
        stx: &Syntax,
        seq_kind: &str,
        bracketed_kind: &str,
        indented_kind: &str,
        category: &str,
        base: usize,
    ) -> Result<()> {
        let seq = stx.node(seq_kind, 1)?;
        let bracketed = seq[0].is(bracketed_kind);
        let (items, close) = if bracketed {
            let args = seq[0].node(bracketed_kind, 3)?;
            self.atom(&args[0], "{", base)?;
            (&args[1], Some(&args[2]))
        } else {
            let args = seq[0].node(indented_kind, 1)?;
            (&args[0], None)
        };
        let ctx = Context::body(base + 2);
        let mut first = true;
        for item in items.list()? {
            if item.is("null") {
                item.empty()?;
                continue;
            }
            if matches!(item, Syntax::Atom(text) if text == ";") {
                self.tight_atom(item, ";", ctx.base)?;
                continue;
            }
            let row = self.bundled_category(category, item, ctx, true)?;
            self.block_row(row, base, first);
            first = false;
        }
        if let Some(close) = close {
            let end = self.atom(close, "}", base)?;
            self.mark(end, Role::Peer(base), base);
        }
        Ok(())
    }

    fn conv_sequence(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        self.indented_category_sequence(
            stx,
            "Lean.Parser.Tactic.Conv.convSeq",
            "Lean.Parser.Tactic.Conv.convSeqBracketed",
            "Lean.Parser.Tactic.Conv.convSeq1Indented",
            "conv",
            base,
        )
    }

    fn grind_sequence(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        self.indented_category_sequence(
            stx,
            "Lean.Parser.Tactic.Grind.grindSeq",
            "Lean.Parser.Tactic.Grind.grindSeqBracketed",
            "Lean.Parser.Tactic.Grind.grindSeq1Indented",
            "grind",
            base,
        )
    }

    fn left_paren(&mut self, stx: &Syntax, base: usize) -> Result<usize> {
        let open = stx.node("Lean.Parser.Term.hygienicLParen", 2)?;
        let hygiene = open[1].node("hygieneInfo", 1)?;
        if !matches!(&hygiene[0], Syntax::Ident { raw, .. } if raw.is_empty()) {
            return Err(hygiene[0].unsupported());
        }
        self.atom(&open[0], "(", base)
    }

    fn universe_arguments(&mut self, args: &[Syntax], ctx: Context) -> Result<()> {
        self.tight_atom(&args[0], ".{", ctx.base)?;
        let mut role = Role::Tight;
        for level in args[1].list()? {
            if matches!(level, Syntax::Atom(text) if text == ",") {
                self.tight_atom(level, ",", ctx.base)?;
                role = ctx.continuation();
            } else {
                let start = self.level(level, ctx)?;
                self.mark(start, role, ctx.base);
            }
        }
        self.tight_atom(&args[2], "}", ctx.base)
    }

    fn level(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        let base = ctx.base;
        if matches!(stx, Syntax::Ident { .. }) {
            return self.ident(stx, base);
        }
        if stx.is("num") {
            return self.term(stx, ctx);
        }
        if stx.is("Lean.Parser.Level.hole") {
            return self.atom(&stx.node("Lean.Parser.Level.hole", 1)?[0], "_", base);
        }
        for (kind, name) in [
            ("Lean.Parser.Level.max", "max"),
            ("Lean.Parser.Level.imax", "imax"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 2)?;
                let start = self.atom(&args[0], name, base)?;
                for level in args[1].list()? {
                    self.level(level, ctx)?;
                }
                return Ok(start);
            }
        }
        if stx.is("Lean.Parser.Level.paren") {
            let args = stx.node("Lean.Parser.Level.paren", 3)?;
            let start = self.atom(&args[0], "(", base)?;
            let level = self.level(&args[1], ctx)?;
            self.mark(level, Role::Tight, base);
            self.tight_atom(&args[2], ")", base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Level.addLit") {
            let args = stx.node("Lean.Parser.Level.addLit", 3)?;
            let start = self.level(&args[0], ctx)?;
            self.atom(&args[1], "+", base)?;
            self.term(&args[2], ctx)?;
            return Ok(start);
        }
        Err(stx.unsupported())
    }
    fn json(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        let base = ctx.base;
        for (kind, open, close) in [
            ("Lean.Json.json{_}", "{", "}"),
            ("Lean.Json.json[_]", "[", "]"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 3)?;
                let start = self.atom(&args[0], open, base)?;
                let mut role = Role::Tight;
                for entry in args[1].list()? {
                    if matches!(entry, Syntax::Atom(text) if text == ",") {
                        self.tight_atom(entry, ",", base)?;
                        role = ctx.continuation();
                    } else {
                        let index = self.json(entry, ctx)?;
                        self.mark(index, role, base);
                    }
                }
                self.tight_atom(&args[2], close, base)?;
                return Ok(start);
            }
        }
        if stx.is("Lean.Json.jsonField") {
            let args = stx.node("Lean.Json.jsonField", 3)?;
            let key = args[0].node("Lean.Json.jsonIdent", 1)?;
            let start = self.term(&key[0], ctx)?;
            self.tight_atom(&args[1], ":", base)?;
            let value = self.json(&args[2], ctx)?;
            self.mark(value, ctx.continuation(), base);
            return Ok(start);
        }
        if stx.is("json.pseudo.antiquot") {
            let args = stx.node("json.pseudo.antiquot", 4)?;
            let start = self.atom(&args[0], "$", base)?;
            args[1].empty()?;
            args[3].empty()?;
            let value = if args[2].is("antiquotNestedExpr") {
                let group = args[2].node("antiquotNestedExpr", 3)?;
                let start = self.atom(&group[0], "(", base)?;
                self.term_after(&group[1], ctx, Role::Tight)?;
                self.tight_atom(&group[2], ")", base)?;
                start
            } else {
                self.ident(&args[2], base)?
            };
            self.mark(value, Role::Tight, base);
            return Ok(start);
        }
        if stx.is("Lean.Json.json_") {
            return self.term(&stx.node("Lean.Json.json_", 1)?[0], ctx);
        }
        if stx.is("Lean.Json.json-_") {
            let args = stx.node("Lean.Json.json-_", 2)?;
            if let [minus] = args[0].list()? {
                let start = self.atom(minus, "-", base)?;
                self.term_after(&args[1], ctx, Role::Tight)?;
                return Ok(start);
            }
            args[0].empty()?;
            return self.term(&args[1], ctx);
        }
        for (kind, keyword) in [
            ("Lean.Json.jsonTrue", "true"),
            ("Lean.Json.jsonFalse", "false"),
            ("Lean.Json.jsonNull", "null"),
        ] {
            if stx.is(kind) {
                return self.atom(&stx.node(kind, 1)?[0], keyword, base);
            }
        }
        Err(stx.unsupported())
    }

    fn match_alternatives(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        self.alternatives(stx, base, ArmBody::Term)
    }

    fn match_discriminants(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        for discr in stx.list()? {
            if matches!(discr, Syntax::Atom(text) if text == ",") {
                self.atom(discr, ",", ctx.base)?;
            } else {
                let parts = discr.node("Lean.Parser.Term.matchDiscr", 2)?;
                if let [name, colon] = parts[0].list()? {
                    let start = self.binder_name(name, ctx.base)?;
                    self.mark(start, ctx.continuation(), ctx.base);
                    self.atom(colon, ":", ctx.base)?;
                } else {
                    parts[0].empty()?;
                }
                self.term_after(&parts[1], ctx, ctx.continuation())?;
            }
        }
        Ok(())
    }

    fn alternatives(&mut self, stx: &Syntax, base: usize, body: ArmBody) -> Result<()> {
        let alts = stx.node("Lean.Parser.Term.matchAlts", 1)?;
        let ctx = Context::body(base + 2);
        for (i, alt) in alts[0].list()?.iter().enumerate() {
            let alt = alt.node("Lean.Parser.Term.matchAlt", 4)?;
            let start = self.atom(&alt[0], "|", ctx.base)?;
            self.mark(
                start,
                if i == 0 {
                    Role::Block(base)
                } else {
                    Role::Peer(ctx.base)
                },
                base,
            );
            for group in alt[1].list()? {
                if matches!(group, Syntax::Atom(text) if text == "|") {
                    self.atom(group, "|", ctx.base)?;
                } else {
                    self.term_list(group, ctx, ctx.continuation())?;
                }
            }
            self.token(&alt[2], ctx.base)?;
            match body {
                ArmBody::Do => self.do_sequence(&alt[3], ctx.base)?,
                ArmBody::Tactic if alt[3].is("Lean.Parser.Tactic.tacticSeq") => {
                    self.tactic_sequence(&alt[3], ctx.base)?;
                }
                ArmBody::Term | ArmBody::Tactic => {
                    self.term_after(&alt[3], ctx, ctx.continuation())?;
                }
            }
        }
        Ok(())
    }

    fn empty_config(&self, stx: &Syntax) -> Result<()> {
        for part in stx.node("Lean.Parser.Term.letConfig", 1)? {
            part.empty()?;
        }
        Ok(())
    }

    fn optional_type(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        match stx.list()? {
            [] => Ok(()),
            [ty] => {
                let args = ty.node("Lean.Parser.Term.typeSpec", 2)?;
                self.atom(&args[0], ":", ctx.base)?;
                self.term_after(&args[1], ctx, ctx.continuation())?;
                Ok(())
            }
            _ => Err(stx.unsupported()),
        }
    }

    fn let_declaration(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        let decl = stx.node("Lean.Parser.Term.letDecl", 1)?;
        self.let_assignment(&decl[0], ctx)?;
        Ok(())
    }

    fn let_assignment(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        if stx.is("Lean.Parser.Term.letEqnsDecl") {
            let args = stx.node("Lean.Parser.Term.letEqnsDecl", 4)?;
            let id = args[0].node("Lean.Parser.Term.letId", 1)?;
            let start = self.binder_name(&id[0], ctx.base)?;
            for binder in args[1].list()? {
                let index = self.binder(binder, ctx)?;
                self.mark(index, ctx.continuation(), ctx.base);
            }
            self.optional_type(&args[2], ctx)?;
            self.match_alternatives(&args[3], ctx.base)?;
            return Ok(start);
        }
        let (args, start) = if stx.is("Lean.Parser.Term.letPatDecl") {
            let args = stx.node("Lean.Parser.Term.letPatDecl", 5)?;
            args[1].empty()?;
            (args, self.term(&args[0], ctx)?)
        } else {
            let kind = if stx.is("Lean.Parser.Term.letIdDeclNoBinders") {
                "Lean.Parser.Term.letIdDeclNoBinders"
            } else {
                "Lean.Parser.Term.letIdDecl"
            };
            let args = stx.node(kind, 5)?;
            let id = args[0].node("Lean.Parser.Term.letId", 1)?;
            let start = self.boundaries.len();
            if id[0].is("hygieneInfo") {
                let info = id[0].node("hygieneInfo", 1)?;
                if !matches!(&info[0], Syntax::Ident { raw, .. } if raw.is_empty()) {
                    return Err(id[0].unsupported());
                }
            } else {
                self.binder_name(&id[0], ctx.base)?;
            }
            for binder in args[1].list()? {
                let index = self.binder(binder, ctx)?;
                self.mark(index, ctx.continuation(), ctx.base);
            }
            (args, start)
        };
        self.optional_type(&args[2], ctx)?;
        self.atom(&args[3], ":=", ctx.base)?;
        self.term_after(&args[4], ctx, ctx.continuation())?;
        Ok(start)
    }

    fn bare_record_puns(stx: &Syntax) -> bool {
        let Ok(args) = stx.node("Lean.Parser.Term.structInst", 6) else {
            return false;
        };
        let Ok(fields) = args[2]
            .node("Lean.Parser.Term.structInstFields", 1)
            .and_then(|parts| parts[0].list())
        else {
            return false;
        };
        !fields.is_empty()
            && args[1].empty().is_ok()
            && args[3]
                .node("Lean.Parser.Term.optEllipsis", 1)
                .is_ok_and(|parts| parts[0].empty().is_ok())
            && args[4].empty().is_ok()
            && fields.iter().all(|field| {
                matches!(field, Syntax::Atom(text) if text == ",")
                    || field
                        .node("Lean.Parser.Term.structInstField", 2)
                        .is_ok_and(|parts| {
                            parts[1].empty().is_ok()
                                && parts[0]
                                    .node("Lean.Parser.Term.structInstLVal", 2)
                                    .is_ok_and(|lhs| {
                                        matches!(lhs[0], Syntax::Ident { .. })
                                            && lhs[1].empty().is_ok()
                                    })
                        })
            })
    }

    fn space_inline_record(&mut self, open: usize, base: usize) {
        if self.boundaries[open + 1].role == Role::Tight {
            self.mark(open + 1, Role::Attached, base);
            self.mark(self.boundaries.len() - 1, Role::Attached, base);
        }
    }

    fn record(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        let args = stx.node("Lean.Parser.Term.structInst", 6)?;
        let start = self.atom(&args[0], "{", ctx.base)?;
        let first = if let [sources, with] = args[1].list()? {
            self.term_list(sources, ctx, Role::Tight)?;
            self.atom(with, "with", ctx.base)?;
            ctx.continuation()
        } else {
            args[1].empty()?;
            Role::Tight
        };
        let mut trailing_col = self.record_fields(&args[2], ctx, first, false)?;
        if let [dots] = args[3].node("Lean.Parser.Term.optEllipsis", 1)?[0].list()? {
            let token = self.atom(dots, "..", ctx.base)?;
            let fields_empty = args[2].node("Lean.Parser.Term.structInstFields", 1)?[0]
                .list()?
                .is_empty();
            if let Some(col) = trailing_col.take() {
                self.mark(token, Role::Peer(col), col);
            } else if fields_empty {
                self.mark(token, first, ctx.base);
            } else {
                self.mark(token, ctx.continuation(), ctx.base);
            }
        } else {
            args[3].node("Lean.Parser.Term.optEllipsis", 1)?[0].empty()?;
        }
        if let [colon, ty] = args[4].list()? {
            let ty_ctx = Context::body(ctx.base + 2);
            let token = self.atom(colon, ":", ctx.base)?;
            if let Some(col) = trailing_col.take() {
                self.mark(token, Role::Peer(col), col);
            }
            self.term_after(ty, ty_ctx, ty_ctx.continuation())?;
        } else {
            args[4].empty()?;
        }
        if let Some(col) = trailing_col {
            let close = self.atom(&args[5], "}", col)?;
            self.mark(close, Role::Peer(col), col);
        } else {
            self.tight_atom(&args[5], "}", ctx.base)?;
        }
        if Self::bare_record_puns(stx) {
            self.space_inline_record(start, ctx.base);
        }
        Ok(start)
    }

    fn record_fields(
        &mut self,
        stx: &Syntax,
        ctx: Context,
        first: Role,
        block: bool,
    ) -> Result<Option<usize>> {
        let args = stx.node("Lean.Parser.Term.structInstFields", 1)?;
        let fields = args[0].list()?;
        let trailing = Self::has_trailing_empty_sep(&args[0]);
        // Lean uses the first field's column as the floor for later fields,
        // even after a comma. A fixed block keeps that column independent of
        // where the surrounding expression wraps.
        let complex = fields.iter().any(|field| {
            field
                .node("Lean.Parser.Term.structInstField", 2)
                .ok()
                .and_then(|parts| parts[1].list().ok())
                .is_some_and(|parts| {
                    if let [_, _, value] = parts {
                        value
                            .node("Lean.Parser.Term.structInstFieldDef", 3)
                            .map_or(true, |args| {
                                !matches!(args[2], Syntax::Ident { .. })
                                    && !["num", "str", "char", "Lean.Parser.Term.dotIdent"]
                                        .iter()
                                        .any(|kind| args[2].is(kind))
                            })
                    } else {
                        false
                    }
                })
        });
        let align = !block && (fields.len() > 2 || complex || trailing);
        let mut role = if align { Role::Block(ctx.base) } else { first };
        let ctx = if align {
            Context::body(ctx.base + 2)
        } else {
            ctx
        };
        for field in fields {
            if field.is("null") {
                field.empty()?;
                continue;
            }
            if let Syntax::Atom(text) = field {
                let expected = if block { ";" } else { "," };
                if text != expected {
                    return Err(field.unsupported());
                }
                self.tight_atom(field, expected, ctx.base)?;
                continue;
            }
            let parts = field.node("Lean.Parser.Term.structInstField", 2)?;
            let lhs = parts[0].node("Lean.Parser.Term.structInstLVal", 2)?;
            let start = self.ident(&lhs[0], ctx.base)?;
            lhs[1].empty()?;
            self.mark(start, role, ctx.base);
            role = if block || align {
                Role::Peer(ctx.base)
            } else {
                ctx.continuation()
            };
            if let [binders, ty, value] = parts[1].list()? {
                for binder in binders.list()? {
                    let index = self.binder(binder, ctx)?;
                    self.mark(index, ctx.continuation(), ctx.base);
                }
                self.optional_type(ty, ctx)?;
                if value.is("Lean.Parser.Term.structInstFieldEqns") {
                    let value = value.node("Lean.Parser.Term.structInstFieldEqns", 2)?;
                    if let [priv_kw] = value[0].list()? {
                        self.atom(priv_kw, "private", ctx.base)?;
                    } else {
                        value[0].empty()?;
                    }
                    self.match_alternatives(&value[1], ctx.base)?;
                } else {
                    let value = value.node("Lean.Parser.Term.structInstFieldDef", 3)?;
                    self.atom(&value[0], ":=", ctx.base)?;
                    if let [priv_kw] = value[1].list()? {
                        self.atom(priv_kw, "private", ctx.base)?;
                    } else {
                        value[1].empty()?;
                    }
                    let value_role = if Self::is_block_binding(&value[2])? {
                        ctx.continuation()
                    } else {
                        Role::Attached
                    };
                    self.term_after(&value[2], ctx, value_role)?;
                }
            } else {
                parts[1].empty()?;
            }
        }
        Ok(trailing.then_some(ctx.base))
    }

    fn do_sequence(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        let bracketed = stx.is("Lean.Parser.Term.doSeqBracketed");
        let items = if bracketed {
            let args = stx.node("Lean.Parser.Term.doSeqBracketed", 3)?;
            self.atom(&args[0], "{", base)?;
            &args[1]
        } else {
            &stx.node("Lean.Parser.Term.doSeqIndent", 1)?[0]
        };
        let ctx = Context::body(base + 2);
        for (i, item) in items.list()?.iter().enumerate() {
            let args = item.node("Lean.Parser.Term.doSeqItem", 2)?;
            let start = self.do_element(&args[0], ctx)?;
            self.block_row(start, base, i == 0);
            if let [semi] = args[1].list()? {
                self.tight_atom(semi, ";", ctx.base)?;
            } else {
                args[1].empty()?;
            }
        }
        if bracketed {
            let close = &stx.node("Lean.Parser.Term.doSeqBracketed", 3)?[2];
            let index = self.atom(close, "}", base)?;
            self.mark(index, Role::Peer(base), base);
        }
        Ok(())
    }

    fn do_element(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        let base = ctx.base;
        if stx.is("Lean.Parser.Term.doRepeat") {
            let args = stx.node("Lean.Parser.Term.doRepeat", 4)?;
            let start = self.atom(&args[0], "repeat", base)?;
            args[1].empty()?;
            args[2].empty()?;
            self.do_sequence(&args[3], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doExpr") {
            return self.term(&stx.node("Lean.Parser.Term.doExpr", 1)?[0], ctx);
        }
        if stx.is("Lean.Parser.Term.doReturn") {
            let args = stx.node("Lean.Parser.Term.doReturn", 2)?;
            let start = self.atom(&args[0], "return", base)?;
            if let [value] = args[1].list()? {
                self.term_after(value, ctx, Role::Attached)?;
            } else {
                args[1].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doLet") {
            let args = stx.node("Lean.Parser.Term.doLet", 4)?;
            let start = self.atom(&args[0], "let", base)?;
            if let [mutable] = args[1].list()? {
                self.atom(mutable, "mut", base)?;
            } else {
                args[1].empty()?;
            }
            self.empty_config(&args[2])?;
            self.let_declaration(&args[3], ctx)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doLetArrow") {
            let args = stx.node("Lean.Parser.Term.doLetArrow", 4)?;
            let start = self.atom(&args[0], "let", base)?;
            if let [mutable] = args[1].list()? {
                self.atom(mutable, "mut", base)?;
            } else {
                args[1].empty()?;
            }
            self.empty_config(&args[2])?;
            self.do_id_assignment(&args[3], ctx)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doLetElse") {
            let args = stx.node("Lean.Parser.Term.doLetElse", 9)?;
            let start = self.atom(&args[0], "let", base)?;
            if let [mutable] = args[1].list()? {
                self.atom(mutable, "mut", base)?;
            } else {
                args[1].empty()?;
            }
            self.empty_config(&args[2])?;
            self.term_after(&args[3], ctx, ctx.continuation())?;
            self.atom(&args[4], ":=", base)?;
            self.term_after(&args[5], ctx, ctx.continuation())?;
            self.do_let_else(&args[6], &args[7], &args[8], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doLetExpr") {
            let args = stx.node("Lean.Parser.Term.doLetExpr", 7)?;
            let start = self.atom(&args[0], "let_expr", base)?;
            let pat_body = self
                .grammar
                .parsers
                .get("Lean.Parser.Term.matchExprPat")
                .ok_or_else(|| args[1].unsupported())?;
            let mut state = GapState::new(true);
            state.after_atom("let_expr");
            let end = self.walk_body(
                pat_body,
                std::slice::from_ref(&args[1]),
                0,
                ctx,
                &mut state,
                0,
            )?;
            if end != 1 {
                return Err(args[1].unsupported());
            }
            self.atom(&args[2], ":=", base)?;
            self.term_after(&args[3], ctx, ctx.continuation())?;
            self.do_let_else(&args[4], &args[5], &args[6], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doReassign") {
            let args = stx.node("Lean.Parser.Term.doReassign", 1)?;
            return self.let_assignment(&args[0], ctx);
        }
        if stx.is("Lean.Parser.Term.doReassignArrow") {
            let args = stx.node("Lean.Parser.Term.doReassignArrow", 1)?;
            return self.do_id_assignment(&args[0], ctx);
        }
        if stx.is("Lean.Parser.Term.doIf") {
            let args = stx.node("Lean.Parser.Term.doIf", 6)?;
            let start = self.atom(&args[0], "if", base)?;
            self.do_condition(&args[1], ctx)?;
            self.atom(&args[2], "then", base)?;
            self.do_sequence(&args[3], base)?;
            for branch in args[4].list()? {
                let parts = branch.node("group", 4)?;
                let keywords = parts[0].node("group", 2)?;
                let index = self.atom(&keywords[0], "else", base)?;
                self.mark(index, Role::Peer(base), base);
                self.atom(&keywords[1], "if", base)?;
                self.do_condition(&parts[1], ctx)?;
                self.atom(&parts[2], "then", base)?;
                self.do_sequence(&parts[3], base)?;
            }
            if let [keyword, body] = args[5].list()? {
                let index = self.atom(keyword, "else", base)?;
                self.mark(index, Role::Peer(base), base);
                self.do_sequence(body, base)?;
            } else {
                args[5].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doFor") {
            let args = stx.node("Lean.Parser.Term.doFor", 6)?;
            let start = self.atom(&args[0], "for", base)?;
            for declaration in args[1].list()? {
                if matches!(declaration, Syntax::Atom(text) if text == ",") {
                    self.tight_atom(declaration, ",", base)?;
                } else {
                    let parts = declaration.node("Lean.Parser.Term.doForDecl", 4)?;
                    self.do_named_prefix(&parts[0], ctx)?;
                    self.term_after(&parts[1], ctx, ctx.continuation())?;
                    self.atom(&parts[2], "in", base)?;
                    self.term_after(&parts[3], ctx, ctx.continuation())?;
                }
            }
            args[2].empty()?;
            args[3].empty()?;
            self.atom(&args[4], "do", base)?;
            self.do_sequence(&args[5], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doUnless") {
            let args = stx.node("Lean.Parser.Term.doUnless", 4)?;
            let start = self.atom(&args[0], "unless", base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            self.atom(&args[2], "do", base)?;
            self.do_sequence(&args[3], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doWhile") {
            let args = stx.node("Lean.Parser.Term.doWhile", 6)?;
            let start = self.atom(&args[0], "while", base)?;
            self.do_condition(&args[1], ctx)?;
            args[2].empty()?;
            args[3].empty()?;
            self.atom(&args[4], "do", base)?;
            self.do_sequence(&args[5], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doMatch") {
            let args = stx.node("Lean.Parser.Term.doMatch", 7)?;
            let start = self.atom(&args[0], "match", base)?;
            self.match_optional_param(&args[1], "Lean.Parser.Term.dependentParam", ctx)?;
            self.match_optional_param(&args[2], "Lean.Parser.Term.generalizingParam", ctx)?;
            self.match_optional_param(&args[3], "Lean.Parser.Term.motive", ctx)?;
            self.match_discriminants(&args[4], ctx)?;
            self.atom(&args[5], "with", base)?;
            self.alternatives(&args[6], base, ArmBody::Do)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Term.doTry") {
            let args = stx.node("Lean.Parser.Term.doTry", 4)?;
            let start = self.atom(&args[0], "try", base)?;
            self.do_sequence(&args[1], base)?;
            for handler in args[2].list()? {
                if handler.is("Lean.Parser.Term.doCatchMatch") {
                    let parts = handler.node("Lean.Parser.Term.doCatchMatch", 2)?;
                    let index = self.atom(&parts[0], "catch", base)?;
                    self.mark(index, Role::Peer(base), base);
                    self.alternatives(&parts[1], base, ArmBody::Do)?;
                } else {
                    let parts = handler.node("Lean.Parser.Term.doCatch", 5)?;
                    let index = self.atom(&parts[0], "catch", base)?;
                    self.mark(index, Role::Peer(base), base);
                    self.binder_name(&parts[1], base)?;
                    if let [colon, ty] = parts[2].list()? {
                        self.atom(colon, ":", base)?;
                        self.term_after(ty, ctx, ctx.continuation())?;
                    } else {
                        parts[2].empty()?;
                    }
                    self.token(&parts[3], base)?;
                    self.do_sequence(&parts[4], base)?;
                }
            }
            if let [finally] = args[3].list()? {
                let parts = finally.node("Lean.Parser.Term.doFinally", 2)?;
                let index = self.atom(&parts[0], "finally", base)?;
                self.mark(index, Role::Peer(base), base);
                self.do_sequence(&parts[1], base)?;
            } else {
                args[3].empty()?;
            }
            return Ok(start);
        }
        for (kind, keyword) in [
            ("Lean.Parser.Term.doBreak", "break"),
            ("Lean.Parser.Term.doContinue", "continue"),
        ] {
            if stx.is(kind) {
                return self.atom(&stx.node(kind, 1)?[0], keyword, base);
            }
        }
        if stx.is("Lean.Parser.Term.doNested") {
            let args = stx.node("Lean.Parser.Term.doNested", 2)?;
            let start = self.atom(&args[0], "do", base)?;
            self.do_sequence(&args[1], base)?;
            return Ok(start);
        }
        self.bundled_category("doElem", stx, ctx, true)
    }

    fn do_id_assignment(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        if stx.is("Lean.Parser.Term.doPatDecl") {
            let args = stx.node("Lean.Parser.Term.doPatDecl", 5)?;
            let start = self.term(&args[0], ctx)?;
            self.optional_type(&args[1], ctx)?;
            self.token(&args[2], ctx.base)?;
            if Self::is_block_do_elem(&args[3]) {
                let base = ctx.base + 2;
                let value = self.do_element(&args[3], Context::body(base))?;
                self.mark(value, Role::Block(ctx.base), base);
            } else {
                let value = self.do_element(&args[3], ctx)?;
                self.mark(value, ctx.continuation(), ctx.base);
            }
            if let [pipe, otherwise, rest] = args[4].list()? {
                self.do_let_else(pipe, otherwise, rest, ctx.base)?;
            } else {
                args[4].empty()?;
            }
            return Ok(start);
        }
        let args = stx.node("Lean.Parser.Term.doIdDecl", 4)?;
        let start = self.ident(&args[0], ctx.base)?;
        self.optional_type(&args[1], ctx)?;
        self.token(&args[2], ctx.base)?;
        if Self::is_block_do_elem(&args[3]) {
            let base = ctx.base + 2;
            let rhs = self.do_element(&args[3], Context::body(base))?;
            self.mark(rhs, Role::Block(ctx.base), base);
        } else {
            let rhs = self.do_element(&args[3], ctx)?;
            self.mark(rhs, ctx.continuation(), ctx.base);
        }
        Ok(start)
    }

    fn do_let_else(
        &mut self,
        pipe: &Syntax,
        otherwise: &Syntax,
        rest: &Syntax,
        base: usize,
    ) -> Result<()> {
        let token = self.atom(pipe, "|", base)?;
        self.mark(token, Role::Peer(base), base);
        self.do_sequence(otherwise, base)?;
        if let [rest] = rest.list()? {
            let enclosing = base.checked_sub(2).ok_or_else(|| rest.unsupported())?;
            self.do_sequence(rest, enclosing)?;
        } else {
            rest.empty()?;
        }
        Ok(())
    }

    fn do_named_prefix(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        if let [name, colon] = stx.list()? {
            self.ident(name, ctx.base)?;
            self.atom(colon, ":", ctx.base)?;
            Ok(())
        } else {
            stx.empty()
        }
    }

    fn do_condition(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        if stx.is("Lean.Parser.Term.doIfLet") {
            let args = stx.node("Lean.Parser.Term.doIfLet", 3)?;
            self.atom(&args[0], "let", ctx.base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            let rhs = if args[2].is("Lean.Parser.Term.doIfLetPure") {
                args[2].node("Lean.Parser.Term.doIfLetPure", 2)?
            } else {
                args[2].node("Lean.Parser.Term.doIfLetBind", 2)?
            };
            self.token(&rhs[0], ctx.base)?;
            self.term_after(&rhs[1], ctx, ctx.continuation())?;
        } else {
            let args = stx.node("Lean.Parser.Term.doIfProp", 2)?;
            self.do_named_prefix(&args[0], ctx)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
        }
        Ok(())
    }

    fn calc(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        let kind = if stx.is("Lean.calcTactic") {
            "Lean.calcTactic"
        } else {
            "Lean.calc"
        };
        let args = stx.node(kind, 2)?;
        let start = self.atom(&args[0], "calc", ctx.base)?;
        let steps = args[1].node("Lean.calcSteps", 2)?;
        let base = ctx.base;
        let ctx = Context::body(base + 2);
        let first = steps[0].node("Lean.calcFirstStep", 2)?;
        let row = self.term(&first[0], ctx)?;
        self.block_row(row, base, true);
        if let [assign, proof] = first[1].list()? {
            self.atom(assign, ":=", ctx.base)?;
            self.term_after(proof, ctx, ctx.continuation())?;
        } else {
            first[1].empty()?;
        }
        for step in steps[1].list()? {
            let args = step.node("Lean.calcStep", 3)?;
            let row = self.term(&args[0], ctx)?;
            self.block_row(row, base, false);
            self.atom(&args[1], ":=", ctx.base)?;
            self.term_after(&args[2], ctx, ctx.continuation())?;
        }
        Ok(start)
    }

    fn tactic_bracketed(&mut self, stx: &Syntax, base: usize) -> Result<usize> {
        let args = stx.node("Lean.Parser.Tactic.tacticSeqBracketed", 3)?;
        let start = self.atom(&args[0], "{", base)?;
        let mut first = true;
        for tactic in args[1].list()? {
            if tactic.is("null") {
                tactic.empty()?;
                continue;
            }
            if matches!(tactic, Syntax::Atom(text) if text == ";") {
                self.tight_atom(tactic, ";", base + 2)?;
                continue;
            }
            let item = self.tactic(tactic, base + 2)?;
            self.mark(
                item,
                if first {
                    Role::Block(base)
                } else {
                    Role::Peer(base + 2)
                },
                base,
            );
            first = false;
        }
        let end = self.atom(&args[2], "}", base)?;
        self.mark(
            end,
            if first { Role::Tight } else { Role::Peer(base) },
            base,
        );
        Ok(start)
    }

    fn tactic_sequence(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        let sequence = stx.node("Lean.Parser.Tactic.tacticSeq", 1)?;
        if sequence[0].is("Lean.Parser.Tactic.tacticSeqBracketed") {
            self.tactic_bracketed(&sequence[0], base)?;
            return Ok(());
        }
        let args = sequence[0].node("Lean.Parser.Tactic.tacticSeq1Indented", 1)?;
        let mut first = true;
        for tactic in args[0].list()? {
            if tactic.is("null") {
                tactic.empty()?;
                continue;
            }
            if matches!(tactic, Syntax::Atom(text) if text == ";") {
                self.tight_atom(tactic, ";", base + 2)?;
                continue;
            }
            let start = self.tactic(tactic, base + 2)?;
            self.mark(
                start,
                if first {
                    Role::Block(base)
                } else {
                    Role::Peer(base + 2)
                },
                base,
            );
            first = false;
        }
        if first {
            return Err(stx.unsupported());
        }
        Ok(())
    }

    fn tactic(&mut self, stx: &Syntax, base: usize) -> Result<usize> {
        let ctx = Context {
            base,
            header: false,
        };
        if stx.is("Lean.Parser.Tactic.tacticSeqBracketed") {
            return self.tactic_bracketed(stx, base);
        }
        if stx.is("canoleanCongrBang") {
            let args = stx.node("canoleanCongrBang", 3)?;
            let start = self.atom(&args[0], "congr!", base)?;
            self.tactic_config(&args[1], ctx)?;
            if let [depth] = args[2].list()? {
                self.term_after(depth, ctx, ctx.continuation())?;
            } else {
                args[2].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.calcTactic") {
            return self.calc(stx, ctx);
        }
        if stx.is("Lean.Parser.Tactic.match") {
            let args = stx.node("Lean.Parser.Tactic.match", 6)?;
            let start = self.atom(&args[0], "match", base)?;
            self.match_optional_param(&args[1], "Lean.Parser.Term.generalizingParam", ctx)?;
            self.match_optional_param(&args[2], "Lean.Parser.Term.motive", ctx)?;
            self.match_discriminants(&args[3], ctx)?;
            self.atom(&args[4], "with", base)?;
            self.alternatives(&args[5], base, ArmBody::Tactic)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.Conv.conv") {
            let args = stx.node("Lean.Parser.Tactic.Conv.conv", 5)?;
            let start = self.atom(&args[0], "conv", base)?;
            if let [at_kw, id] = args[1].list()? {
                self.atom(at_kw, "at", base)?;
                self.ident(id, base)?;
            } else {
                args[1].empty()?;
            }
            if let [in_kw, occs, target] = args[2].list()? {
                self.atom(in_kw, "in", base)?;
                if let [occ] = occs.list()? {
                    let occ_body = self
                        .grammar
                        .parsers
                        .get("Lean.Parser.Tactic.Conv.occs")
                        .ok_or_else(|| occ.unsupported())?;
                    let mut state = GapState::new(false);
                    state.after_atom("in");
                    let end =
                        self.walk_body(occ_body, std::slice::from_ref(occ), 0, ctx, &mut state, 0)?;
                    if end != 1 {
                        return Err(occ.unsupported());
                    }
                } else {
                    occs.empty()?;
                }
                self.term_after(target, ctx, ctx.continuation())?;
            } else {
                args[2].empty()?;
            }
            self.atom(&args[3], "=>", base)?;
            self.conv_sequence(&args[4], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.replace") {
            let args = stx.node("Lean.Parser.Tactic.replace", 2)?;
            let start = self.atom(&args[0], "replace", base)?;
            self.let_declaration(&args[1], ctx)?;
            return Ok(start);
        }
        if stx.is("tacticFunext___") {
            let args = stx.node("tacticFunext___", 2)?;
            let start = self.atom(&args[0], "funext", base)?;
            for name in args[1].list()? {
                let index = self.binder_name(name, base)?;
                self.mark(index, Role::Flow(base), base);
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.tacticSuffices_") {
            let args = stx.node("Lean.Parser.Tactic.tacticSuffices_", 2)?;
            let start = self.atom(&args[0], "suffices", base)?;
            self.suffices_decl(&args[1], ctx)?;
            return Ok(start);
        }
        for (kind, keyword) in [
            ("Lean.Parser.Tactic.exact", "exact"),
            ("Lean.Parser.Tactic.apply", "apply"),
            ("Lean.Parser.Tactic.refine", "refine"),
            ("Lean.Parser.Tactic.show", "show"),
            ("Lean.Parser.Tactic.specialize", "specialize"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 2)?;
                let start = self.atom(&args[0], keyword, base)?;
                self.term_after(&args[1], ctx, Role::Flow(base))?;
                return Ok(start);
            }
        }
        if stx.is("Lean.Parser.Tactic.intro") {
            let args = stx.node("Lean.Parser.Tactic.intro", 2)?;
            let start = self.atom(&args[0], "intro", base)?;
            for id in args[1].list()? {
                let token = self.term(id, ctx)?;
                self.mark(token, Role::Flow(base), base);
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.intros") {
            let args = stx.node("Lean.Parser.Tactic.intros", 2)?;
            let start = self.atom(&args[0], "intros", base)?;
            for id in args[1].list()? {
                let token = self.binder_name(id, base)?;
                self.mark(token, Role::Flow(base), base);
            }
            return Ok(start);
        }
        if stx.is("Lean.Elab.Tactic.Ext.ext") {
            let args = stx.node("Lean.Elab.Tactic.Ext.ext", 3)?;
            let start = self.atom(&args[0], "ext", base)?;
            for pat in args[1].list()? {
                let index = self.boundaries.len();
                self.grammar(pat, ctx)?;
                if self.boundaries.len() > index {
                    self.mark(index, Role::Flow(base), base);
                }
            }
            if let [colon, depth] = args[2].list()? {
                self.atom(colon, ":", base)?;
                self.term(depth, ctx)?;
            } else {
                args[2].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.Elab.Tactic.Ext.tacticExt1___") {
            let args = stx.node("Lean.Elab.Tactic.Ext.tacticExt1___", 2)?;
            let start = self.atom(&args[0], "ext1", base)?;
            for pat in args[1].list()? {
                let index = self.boundaries.len();
                self.grammar(pat, ctx)?;
                if self.boundaries.len() > index {
                    self.mark(index, Role::Flow(base), base);
                }
            }
            return Ok(start);
        }
        for (kind, keyword) in [
            ("Lean.Parser.Tactic.tacticHave__", "have"),
            ("Lean.Parser.Tactic.tacticHaveI__", "haveI"),
            ("Lean.Parser.Tactic.tacticLet__", "let"),
            ("Lean.Parser.Tactic.tacticLetI__", "letI"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 3)?;
                let start = self.atom(&args[0], keyword, base)?;
                self.empty_config(&args[1])?;
                self.let_declaration(&args[2], ctx)?;
                return Ok(start);
            }
        }
        if stx.is("Lean.Parser.Tactic.tacticRfl") {
            return self.atom(
                &stx.node("Lean.Parser.Tactic.tacticRfl", 1)?[0],
                "rfl",
                base,
            );
        }
        for (kind, keyword) in [
            ("Lean.Parser.Tactic.assumption", "assumption"),
            ("Lean.Parser.Tactic.tacticInfer_instance", "infer_instance"),
            ("Lean.Parser.Tactic.substVars", "subst_vars"),
            ("Lean.Parser.Tactic.tacticAnd_intros", "and_intros"),
            ("Lean.Parser.Tactic.tacticTrivial", "trivial"),
            ("Lean.Parser.Tactic.tacticNofun", "nofun"),
            ("Lean.Parser.Tactic.contradiction", "contradiction"),
            ("Lean.Parser.Tactic.tacticExfalso", "exfalso"),
            ("Lean.Parser.Tactic.done", "done"),
            ("Lean.Parser.Tactic.left", "left"),
            ("Lean.Parser.Tactic.right", "right"),
        ] {
            if stx.is(kind) {
                return self.atom(&stx.node(kind, 1)?[0], keyword, base);
            }
        }
        for (kind, keyword) in [
            ("Lean.Parser.Tactic.constructor", "constructor"),
            ("Lean.Parser.Tactic.decide", "decide"),
            ("Lean.Parser.Tactic.omega", "omega"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 2)?;
                let start = self.atom(&args[0], keyword, base)?;
                self.tactic_config(&args[1], ctx)?;
                return Ok(start);
            }
        }
        for (kind, keyword) in [
            ("Lean.Parser.Tactic.tacticExists_,,", "exists"),
            ("Lean.Parser.Tactic.tacticNomatch_,,", "nomatch"),
            ("Lean.Parser.Tactic.clear", "clear"),
            ("Lean.Parser.Tactic.revert", "revert"),
            ("Lean.Parser.Tactic.congr", "congr"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 2)?;
                let start = self.atom(&args[0], keyword, base)?;
                self.term_list(&args[1], ctx, ctx.continuation())?;
                return Ok(start);
            }
        }
        if stx.is("tacticBy_cases_:_") {
            let args = stx.node("tacticBy_cases_:_", 3)?;
            let start = self.atom(&args[0], "by_cases", base)?;
            match args[1].list()? {
                [] => {}
                [name, colon] => {
                    self.ident(name, base)?;
                    self.atom(colon, ":", base)?;
                }
                _ => return Err(args[1].unsupported()),
            }
            self.term_after(&args[2], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.renameI") {
            let args = stx.node("Lean.Parser.Tactic.renameI", 2)?;
            let start = self.atom(&args[0], "rename_i", base)?;
            self.tactic_binders(&args[1], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.tacticNext_=>_") {
            let args = stx.node("Lean.Parser.Tactic.tacticNext_=>_", 4)?;
            let start = self.atom(&args[0], "next", base)?;
            self.tactic_binders(&args[1], base)?;
            self.atom(&args[2], "=>", base)?;
            self.tactic_sequence(&args[3], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.tactic_<;>_") {
            let args = stx.node("Lean.Parser.Tactic.tactic_<;>_", 3)?;
            let start = self.tactic(&args[0], base)?;
            self.atom(&args[1], "<;>", base)?;
            self.tactic(&args[2], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.paren") {
            let args = stx.node("Lean.Parser.Tactic.paren", 3)?;
            let start = self.atom(&args[0], "(", base)?;
            self.tactic_sequence(&args[1], base)?;
            let end = self.atom(&args[2], ")", base)?;
            self.mark(end, Role::Peer(base), base);
            return Ok(start);
        }
        for (kind, keyword) in [
            ("Lean.Parser.Tactic.tacticTry_", "try"),
            ("Lean.Parser.Tactic.tacticRepeat_", "repeat"),
            ("Lean.Parser.Tactic.allGoals", "all_goals"),
            ("Lean.Parser.Tactic.anyGoals", "any_goals"),
            ("Lean.Parser.Tactic.focus", "focus"),
            ("Lean.Parser.Tactic.repeat'", "repeat'"),
            ("Lean.Parser.Tactic.repeat1'", "repeat1'"),
            ("Lean.Parser.Tactic.classical", "classical"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 2)?;
                let start = self.atom(&args[0], keyword, base)?;
                self.tactic_sequence(&args[1], base)?;
                return Ok(start);
            }
        }
        if stx.is("Lean.Parser.Tactic.first") || stx.is("Lean.solveTactic") {
            let (kind, keyword) = if stx.is("Lean.solveTactic") {
                ("Lean.solveTactic", "solve")
            } else {
                ("Lean.Parser.Tactic.first", "first")
            };
            let args = stx.node(kind, 2)?;
            let start = self.atom(&args[0], keyword, base)?;
            for (i, branch) in args[1].list()?.iter().enumerate() {
                let parts = branch.node("group", 2)?;
                let index = self.atom(&parts[0], "|", base + 2)?;
                self.block_row(index, base, i == 0);
                self.tactic_sequence(&parts[1], base + 2)?;
            }
            return Ok(start);
        }
        if stx.is("Lean.cdot") {
            let args = stx.node("Lean.cdot", 2)?;
            let symbol = &args[0].node("Lean.cdotTk", 1)?[0];
            let start = match symbol {
                Syntax::Atom(text) if text == "·" || text == "." => {
                    self.atom(symbol, text, base)?
                }
                _ => return Err(symbol.unsupported()),
            };
            self.tactic_sequence(&args[1], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.case") || stx.is("Lean.Parser.Tactic.case'") {
            let (kind, keyword) = if stx.is("Lean.Parser.Tactic.case") {
                ("Lean.Parser.Tactic.case", "case")
            } else {
                ("Lean.Parser.Tactic.case'", "case'")
            };
            let args = stx.node(kind, 4)?;
            let start = self.atom(&args[0], keyword, base)?;
            for case in args[1].list()? {
                if matches!(case, Syntax::Atom(text) if text == "|") {
                    self.atom(case, "|", base)?;
                    continue;
                }
                let parts = case.node("Lean.Parser.Tactic.caseArg", 2)?;
                self.binder_name(&parts[0].node("Lean.binderIdent", 1)?[0], base)?;
                self.tactic_binders(&parts[1], base)?;
            }
            self.token(&args[2], base)?;
            self.tactic_sequence(&args[3], base)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.rcases") {
            let args = stx.node("Lean.Parser.Tactic.rcases", 3)?;
            let start = self.atom(&args[0], "rcases", base)?;
            self.elimination_targets(&args[1], ctx)?;
            if let [with, pattern] = args[2].list()? {
                self.atom(with, "with", base)?;
                self.grammar(pattern, ctx)?;
            } else {
                args[2].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.rintro") {
            let args = stx.node("Lean.Parser.Tactic.rintro", 3)?;
            let start = self.atom(&args[0], "rintro", base)?;
            self.grammar(&args[1], ctx)?;
            if let [colon, ty] = args[2].list()? {
                self.atom(colon, ":", base)?;
                self.term_after(ty, ctx, ctx.continuation())?;
            } else {
                args[2].empty()?;
            }
            return Ok(start);
        }
        for kind in [
            "Lean.Parser.Tactic.rwSeq",
            "Lean.Parser.Tactic.rewriteSeq",
            "Lean.Parser.Tactic.rwa",
            "Lean.Parser.Tactic.rwaAt",
            "Lean.Parser.Tactic.rwaAtLegacyLocation",
            "Lean.Parser.Tactic.simp",
            "Lean.Parser.Tactic.simpAll",
            "Lean.Parser.Tactic.simpAutoUnfold",
            "Lean.Parser.Tactic.dsimp",
            "Lean.Parser.Tactic.change",
            "Lean.Parser.Tactic.subst",
            "Lean.Parser.Tactic.obtain",
            "Lean.Parser.Tactic.simpa",
            "Lean.Parser.Tactic.simpaUsingBang",
            "Lean.Parser.Tactic.unfold",
            "Lean.Parser.Tactic.split",
            "Lean.Parser.Tactic.symm",
            "Lean.Parser.Tactic.generalize",
        ] {
            if stx.is(kind) {
                let start = self.boundaries.len();
                let Syntax::Node { children, .. } = stx else {
                    return Err(stx.unsupported());
                };
                self.grammar_children(children, ctx)?;
                return Ok(start);
            }
        }
        for (kind, keyword, arity) in [
            ("Lean.Parser.Tactic.cases", "cases", 4),
            ("Lean.Parser.Tactic.induction", "induction", 5),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, arity)?;
                let start = self.atom(&args[0], keyword, base)?;
                self.elimination_targets(&args[1], ctx)?;
                for (i, modifier) in args[2..arity - 1].iter().enumerate() {
                    if modifier.list()?.is_empty() {
                        continue;
                    }
                    let parts = modifier.list()?;
                    if i == 0 {
                        let [keyword, eliminator] = parts else {
                            return Err(modifier.unsupported());
                        };
                        self.atom(keyword, "using", base)?;
                        self.term_after(eliminator, ctx, ctx.continuation())?;
                    } else {
                        let Some((keyword, names)) = parts.split_first() else {
                            return Err(modifier.unsupported());
                        };
                        self.atom(keyword, "generalizing", base)?;
                        for name in names {
                            self.grammar(name, ctx)?;
                        }
                    }
                }
                if let [alts] = args[arity - 1].list()? {
                    self.induction_alts(alts, base)?;
                } else {
                    args[arity - 1].empty()?;
                }
                return Ok(start);
            }
        }
        if stx.is("Lean.Parser.Tactic.funInduction") {
            let args = stx.node("Lean.Parser.Tactic.funInduction", 4)?;
            let start = self.atom(&args[0], "fun_induction", base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            if let [keyword, names] = args[2].list()? {
                self.atom(keyword, "generalizing", base)?;
                for name in names.list()? {
                    self.term_after(name, ctx, ctx.continuation())?;
                }
            } else {
                args[2].empty()?;
            }
            if let [alts] = args[3].list()? {
                self.induction_alts(alts, base)?;
            } else {
                args[3].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Tactic.funCases") {
            let args = stx.node("Lean.Parser.Tactic.funCases", 3)?;
            let start = self.atom(&args[0], "fun_cases", base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
            if let [alts] = args[2].list()? {
                self.induction_alts(alts, base)?;
            } else {
                args[2].empty()?;
            }
            return Ok(start);
        }
        self.bundled_category("tactic", stx, ctx, true)
    }

    fn tactic_binders(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        for binder in stx.list()? {
            self.binder_name(&binder.node("Lean.binderIdent", 1)?[0], base)?;
        }
        Ok(())
    }

    fn tactic_config(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        let base = ctx.base;
        for item in stx.node("Lean.Parser.Tactic.optConfig", 1)?[0].list()? {
            let option = &item.node("Lean.Parser.Tactic.configItem", 1)?[0];
            if option.is("Lean.Parser.Tactic.valConfigItem") {
                let args = option.node("Lean.Parser.Tactic.valConfigItem", 5)?;
                self.atom(&args[0], "(", base)?;
                let name = self.ident(&args[1], base)?;
                self.mark(name, Role::Tight, base);
                self.atom(&args[2], ":=", base)?;
                self.term_after(&args[3], ctx, ctx.continuation())?;
                self.tight_atom(&args[4], ")", base)?;
            } else {
                let (kind, sign) = if option.is("Lean.Parser.Tactic.posConfigItem") {
                    ("Lean.Parser.Tactic.posConfigItem", "+")
                } else {
                    ("Lean.Parser.Tactic.negConfigItem", "-")
                };
                let args = option.node(kind, 2)?;
                self.atom(&args[0], sign, base)?;
                let name = self.ident(&args[1], base)?;
                self.mark(name, Role::Tight, base);
            }
        }
        Ok(())
    }

    fn tactic_location(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        let args = stx.node("Lean.Parser.Tactic.location", 2)?;
        self.atom(&args[0], "at", ctx.base)?;
        if args[1].is("Lean.Parser.Tactic.locationWildcard") {
            let wildcard = args[1].node("Lean.Parser.Tactic.locationWildcard", 1)?;
            self.atom(&wildcard[0], "*", ctx.base)?;
        } else {
            let hypotheses = args[1].node("Lean.Parser.Tactic.locationHyp", 1)?;
            for entry in hypotheses[0].list()? {
                if entry.is("Lean.Parser.Tactic.locationType") {
                    let target = &entry.node("Lean.Parser.Tactic.locationType", 1)?[0]
                        .node("patternIgnore", 1)?[0];
                    if target.is("group") {
                        let ascii = target.node("group", 2)?;
                        self.atom(&ascii[0], "|", ctx.base)?;
                        self.tight_atom(&ascii[1], "-", ctx.base)?;
                    } else {
                        self.atom(&target.node("token.⊢", 1)?[0], "⊢", ctx.base)?;
                    }
                } else {
                    self.term_after(entry, ctx, Role::Attached)?;
                }
            }
        }
        Ok(())
    }

    fn elimination_targets(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        let base = ctx.base;
        for target in stx.list()? {
            if matches!(target, Syntax::Atom(text) if text == ",") {
                self.tight_atom(target, ",", base)?;
            } else {
                let target = target.node("Lean.Parser.Tactic.elimTarget", 2)?;
                if let [name, colon] = target[0].list()? {
                    let name = self.binder_name(&name.node("Lean.binderIdent", 1)?[0], base)?;
                    self.mark(name, ctx.continuation(), base);
                    self.atom(colon, ":", base)?;
                } else {
                    target[0].empty()?;
                }
                self.term_after(&target[1], ctx, ctx.continuation())?;
            }
        }
        Ok(())
    }

    fn induction_alts(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        let args = stx.node("Lean.Parser.Tactic.inductionAlts", 3)?;
        self.atom(&args[0], "with", base)?;
        let alt_base = base + 2;
        let has_pre_tactic = if let [tac] = args[1].list()? {
            let row = self.tactic(tac, alt_base)?;
            self.block_row(row, base, true);
            true
        } else {
            args[1].empty()?;
            false
        };
        for (i, alt) in args[2].list()?.iter().enumerate() {
            let parts = alt.node("Lean.Parser.Tactic.inductionAlt", 2)?;
            let mut first = true;
            for lhs in parts[0].list()? {
                let lhs = lhs.node("Lean.Parser.Tactic.inductionAltLHS", 3)?;
                let pipe = self.atom(&lhs[0], "|", alt_base)?;
                if first {
                    self.block_row(pipe, base, !has_pre_tactic && i == 0);
                    first = false;
                }
                if lhs[1].is("Lean.Parser.Term.hole") {
                    self.binder_name(&lhs[1], alt_base)?;
                } else {
                    let name = lhs[1].node("group", 2)?;
                    let explicit = if let [at] = name[0].list()? {
                        self.atom(at, "@", alt_base)?;
                        true
                    } else {
                        name[0].empty()?;
                        false
                    };
                    let name = self.ident(&name[1], alt_base)?;
                    if explicit {
                        self.mark(name, Role::Tight, alt_base);
                    }
                }
                for binder in lhs[2].list()? {
                    self.binder(binder, Context::body(alt_base))?;
                }
            }
            if let [arrow, body] = parts[1].list()? {
                self.atom(arrow, "=>", alt_base)?;
                if body.is("Lean.Parser.Term.hole") || body.is("Lean.Parser.Term.syntheticHole") {
                    self.term_after(body, Context::body(alt_base), Role::Attached)?;
                } else {
                    self.tactic_sequence(body, alt_base)?;
                }
            } else {
                parts[1].empty()?;
            }
        }
        Ok(())
    }

    fn grammar(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        if stx.is("Lean.Parser.Tactic.optConfig") {
            return self.tactic_config(stx, ctx);
        }
        if stx.is("Lean.Parser.Tactic.location") {
            return self.tactic_location(stx, ctx);
        }
        if stx.is("Lean.Parser.Tactic.discharger") {
            let args = stx.node("Lean.Parser.Tactic.discharger", 5)?;
            self.atom(&args[0], "(", ctx.base)?;
            let kw = &args[1].node("patternIgnore", 1)?[0];
            let (kind, keyword) = if kw.is("token.disch") {
                ("token.disch", "disch")
            } else {
                ("token.discharger", "discharger")
            };
            self.tight_atom(&kw.node(kind, 1)?[0], keyword, ctx.base)?;
            self.atom(&args[2], ":=", ctx.base)?;
            self.tactic_sequence(&args[3], ctx.base)?;
            let end = self.atom(&args[4], ")", ctx.base)?;
            self.mark(end, Role::Peer(ctx.base), ctx.base);
            return Ok(());
        }
        if stx.is("Lean.Parser.Tactic.simpErase") {
            let args = stx.node("Lean.Parser.Tactic.simpErase", 2)?;
            self.atom(&args[0], "-", ctx.base)?;
            self.term_after(&args[1], ctx, Role::Tight)?;
            return Ok(());
        }
        match stx {
            Syntax::Atom(text) if text.is_empty() => Ok(()),
            Syntax::Atom(_) | Syntax::Ident { .. } => {
                self.token(stx, ctx.base)?;
                Ok(())
            }
            Syntax::Node { kind, children } if kind.is("Lean.Parser.Term.attrInstance") => {
                let [attr_kind, attr] = children.as_slice() else {
                    return Err(stx.unsupported());
                };
                self.grammar(attr_kind, ctx)?;
                self.bundled_category("attr", attr, ctx, false)?;
                Ok(())
            }
            Syntax::Node { kind, children } if kind.is("Lean.Parser.Command.eraseAttr") => {
                let [minus, name] = children.as_slice() else {
                    return Err(stx.unsupported());
                };
                self.atom(minus, "-", ctx.base)?;
                let ident = self.token(name, ctx.base)?;
                self.mark(ident, Role::Tight, ctx.base);
                Ok(())
            }
            Syntax::Node { kind, children }
                if [
                    "null",
                    "Lean.binderIdent",
                    "Lean.explicitBinders",
                    "Lean.unbracketedExplicitBinders",
                    "Lean.bracketedExplicitBinders",
                    "Lean.Parser.Command.openSimple",
                    "Lean.Parser.Command.openScoped",
                    "Lean.Parser.Command.openOnly",
                    "Lean.Parser.Command.openHiding",
                    "Lean.Parser.Command.openRenaming",
                    "Lean.Parser.Command.openRenamingItem",
                    "Lean.Parser.Command.sectionHeader",
                    "Lean.Parser.Module.public",
                    "Lean.Parser.Module.meta",
                    "Lean.Parser.Module.all",
                    "Lean.Parser.Command.private",
                    "Lean.Parser.Command.public",
                    "Lean.Parser.Command.protected",
                    "Lean.Parser.Command.meta",
                    "Lean.Parser.Command.noncomputable",
                    "Lean.Parser.Command.unsafe",
                    "Lean.Parser.Command.partial",
                    "Lean.Parser.Command.nonrec",
                    "Lean.Parser.Term.attrKind",
                    "Lean.Parser.Term.local",
                    "Lean.Parser.Term.scoped",
                    "Lean.Parser.Tactic.rwRuleSeq",
                    "Lean.Parser.Tactic.rwRule",
                    "Lean.Parser.Tactic.simpLemma",
                    "Lean.Parser.Tactic.simpStar",
                    "Lean.Parser.Tactic.simpPre",
                    "Lean.Parser.Tactic.simpPost",
                    "Lean.Parser.Tactic.simpArgs",
                    "Lean.Parser.Tactic.simpaArgsRest",
                    "Lean.Parser.Tactic.simpaUsingBangArgsRest",
                    "Lean.Parser.Tactic.generalizeArg",
                    "Lean.Parser.Tactic.rcasesPatLo",
                    "Lean.Parser.Tactic.rcasesPatMed",
                    "Lean.Parser.Tactic.rcasesPat.one",
                    "Lean.Parser.Tactic.rcasesPat.tuple",
                    "Lean.Parser.Tactic.rcasesPat.paren",
                    "Lean.Parser.Tactic.rcasesPat.clear",
                    "Lean.Parser.Tactic.rcasesPat.ignore",
                    "Lean.Parser.Tactic.rcasesPat.explicit",
                    "Lean.Parser.Tactic.rintroPat.one",
                    "Lean.Parser.Tactic.rintroPat.binder",
                ]
                .iter()
                .any(|name| kind.is(name)) =>
            {
                self.grammar_children(children, ctx)
            }
            _ => {
                if stx.is("Lean.Parser.Term.explicitBinder")
                    || stx.is("Lean.Parser.Term.implicitBinder")
                    || stx.is("Lean.Parser.Term.strictImplicitBinder")
                    || stx.is("Lean.Parser.Term.instBinder")
                {
                    self.binder(stx, ctx)?;
                } else {
                    self.term(stx, ctx)?;
                }
                Ok(())
            }
        }
    }

    fn grammar_children(&mut self, children: &[Syntax], ctx: Context) -> Result<()> {
        let mut after_open = false;
        let mut after_separator = false;
        for child in children {
            let start = self.boundaries.len();
            self.grammar(child, ctx)?;
            if start != self.boundaries.len() {
                if after_open
                    || matches!(child, Syntax::Atom(text) if ["]", "⟩", ")", ","].contains(&text.as_str()))
                {
                    self.mark(start, Role::Tight, ctx.base);
                } else if after_separator {
                    self.mark(start, ctx.continuation(), ctx.base);
                }
                after_open = matches!(child, Syntax::Atom(text) if ["[", "@[", "⟨", "(", "@"].contains(&text.as_str()));
                after_separator = matches!(child, Syntax::Atom(text) if text == "," || text == ";");
            }
        }
        Ok(())
    }

    fn binder(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        let base = ctx.base;
        if matches!(stx, Syntax::Ident { .. }) {
            return self.ident(stx, base);
        }
        if stx.is("Lean.Parser.Term.hole") {
            return self.term(stx, ctx);
        }
        if stx.is("Lean.Parser.Term.instBinder") {
            let args = stx.node("Lean.Parser.Term.instBinder", 4)?;
            let start = self.atom(&args[0], "[", base)?;
            let role = if let [name, colon] = args[1].list()? {
                let token = self.ident(name, base)?;
                self.mark(token, Role::Tight, base);
                self.atom(colon, ":", base)?;
                ctx.continuation()
            } else {
                args[1].empty()?;
                Role::Tight
            };
            self.term_after(&args[2], ctx, role)?;
            self.tight_atom(&args[3], "]", base)?;
            return Ok(start);
        }
        let (args, left, right, close_index) = if stx.is("Lean.Parser.Term.explicitBinder") {
            let args = stx.node("Lean.Parser.Term.explicitBinder", 5)?;
            (args, "(", ")", 4)
        } else if stx.is("Lean.Parser.Term.strictImplicitBinder") {
            (
                stx.node("Lean.Parser.Term.strictImplicitBinder", 4)?,
                "⦃",
                "⦄",
                3,
            )
        } else {
            (stx.node("Lean.Parser.Term.implicitBinder", 4)?, "{", "}", 3)
        };
        let start = self.binder_delimiter(&args[0], left, "{", base)?;
        let names = args[1].list()?;
        if names.is_empty() {
            return Err(stx.unsupported());
        }
        for (index, name) in names.iter().enumerate() {
            let token = self.binder_name(name, base)?;
            self.mark(
                token,
                if index == 0 {
                    Role::Tight
                } else {
                    ctx.continuation()
                },
                base,
            );
        }
        let ty = args[2].list()?;
        if !ty.is_empty() {
            let [colon, ty] = ty else {
                return Err(stx.unsupported());
            };
            self.atom(colon, ":", base)?;
            self.term_after(ty, ctx, ctx.continuation())?;
        }
        if close_index == 4 {
            self.structure_field_default(&args[3], ctx)?;
        }
        let end = self.binder_delimiter(&args[close_index], right, "}", base)?;
        self.mark(end, Role::Tight, base);
        Ok(start)
    }

    fn binder_delimiter(
        &mut self,
        stx: &Syntax,
        symbol: &str,
        ascii: &str,
        base: usize,
    ) -> Result<usize> {
        if matches!(symbol, "⦃" | "⦄") && stx.is("group") {
            let parts = stx.node("group", 2)?;
            let start = self.atom(&parts[0], ascii, base)?;
            self.tight_atom(&parts[1], ascii, base)?;
            Ok(start)
        } else {
            self.atom(stx, symbol, base)
        }
    }

    fn binder_name(&mut self, stx: &Syntax, base: usize) -> Result<usize> {
        if stx.is("Lean.Parser.Term.hole") {
            self.term(stx, Context::body(base))
        } else {
            self.ident(stx, base)
        }
    }

    fn signature(&mut self, stx: &Syntax, required: bool, base: usize) -> Result<()> {
        let ctx = Context { base, header: true };
        let args = stx.node(
            if required {
                "Lean.Parser.Command.declSig"
            } else {
                "Lean.Parser.Command.optDeclSig"
            },
            2,
        )?;
        for binder in args[0].list()? {
            let start = self.binder(binder, ctx)?;
            self.mark(start, ctx.continuation(), base);
        }
        let ty = if required {
            Some(&args[1])
        } else {
            match args[1].list()? {
                [] => None,
                [ty] => Some(ty),
                _ => return Err(args[1].unsupported()),
            }
        };
        if let Some(ty) = ty {
            let args = ty.node("Lean.Parser.Term.typeSpec", 2)?;
            self.atom(&args[0], ":", base)?;
            self.term_after(&args[1], ctx, ctx.continuation())?;
        }
        Ok(())
    }

    fn suffices_decl(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        let decl = stx.node("Lean.Parser.Term.sufficesDecl", 3)?;
        if decl[0].is("group") {
            let binder = decl[0].node("group", 2)?;
            self.binder_name(&binder[0], ctx.base)?;
            self.atom(&binder[1], ":", ctx.base)?;
        } else {
            let hygiene = decl[0].node("hygieneInfo", 1)?;
            if !matches!(&hygiene[0], Syntax::Ident { raw, .. } if raw.is_empty()) {
                return Err(hygiene[0].unsupported());
            }
        }
        self.term_after(&decl[1], ctx, ctx.continuation())?;
        self.show_rhs(&decl[2], ctx)?;
        Ok(())
    }

    fn show_rhs(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        if stx.is("Lean.Parser.Term.fromTerm") {
            let rhs = stx.node("Lean.Parser.Term.fromTerm", 2)?;
            self.atom(&rhs[0], "from", ctx.base)?;
            self.term_after(&rhs[1], ctx, ctx.continuation())?;
        } else {
            self.term_after(stx, ctx, Role::Attached)?;
        }
        Ok(())
    }

    fn declaration(&mut self, stx: &Syntax) -> Result<usize> {
        let declaration = stx.node("Lean.Parser.Command.declaration", 2)?;
        let start = self.boundaries.len();
        let modifiers = declaration[0].node("Lean.Parser.Command.declModifiers", 7)?;
        if let [doc] = modifiers[0].list()? {
            self.documentation(doc, "Lean.Parser.Command.docComment", "/--", 0)?;
        } else {
            modifiers[0].empty()?;
        }
        let documented = self.boundaries.len() != start;
        let attributed = if let [attrs] = modifiers[1].list()? {
            let index = self.declaration_attributes(attrs)?;
            if documented {
                self.mark(index, Role::Documentation, 0);
            }
            true
        } else {
            modifiers[1].empty()?;
            false
        };
        let heading = self.boundaries.len();
        for modifier in &modifiers[2..] {
            if let [item] = modifier.list()? {
                self.grammar(item, Context::body(0))?;
            } else {
                modifier.empty()?;
            }
        }
        let stx = &declaration[1];
        if stx.is("Lean.Parser.Command.inductive")
            || stx.is("Lean.Parser.Command.coinductive")
            || stx.is("Lean.Parser.Command.classInductive")
            || stx.is("Lean.Parser.Command.structure")
            || stx.is("Lean.Parser.Command.instance")
        {
            self.extended_declaration(stx)?;
            if documented || attributed {
                self.mark(heading, Role::Documentation, 0);
            }
            return Ok(start);
        }
        for (kind, keyword, has_value) in [
            ("Lean.Parser.Command.axiom", "axiom", false),
            ("Lean.Parser.Command.opaque", "opaque", true),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, if has_value { 4 } else { 3 })?;
                self.atom(&args[0], keyword, 0)?;
                if documented || attributed {
                    self.mark(heading, Role::Documentation, 0);
                }
                self.decl_id(&args[1])?;
                self.signature(&args[2], true, 0)?;
                if has_value {
                    if let [value] = args[3].list()? {
                        self.declaration_value(value)?;
                    } else {
                        args[3].empty()?;
                    }
                }
                return Ok(start);
            }
        }
        let (args, keyword, named, required) = if stx.is("Lean.Parser.Command.definition") {
            let args = stx.node("Lean.Parser.Command.definition", 5)?;
            (args, "def", true, false)
        } else if stx.is("Lean.Parser.Command.abbrev") {
            (
                stx.node("Lean.Parser.Command.abbrev", 4)?,
                "abbrev",
                true,
                false,
            )
        } else if stx.is("Lean.Parser.Command.theorem") {
            (
                stx.node("Lean.Parser.Command.theorem", 4)?,
                "theorem",
                true,
                true,
            )
        } else {
            (
                stx.node("Lean.Parser.Command.example", 3)?,
                "example",
                false,
                false,
            )
        };
        self.atom(&args[0], keyword, 0)?;
        if documented || attributed {
            self.mark(heading, Role::Documentation, 0);
        }
        let signature_index = if named {
            self.decl_id(&args[1])?;
            2
        } else {
            1
        };
        self.signature(&args[signature_index], required, 0)?;
        self.declaration_value(&args[signature_index + 1])?;
        if keyword == "def" {
            self.deriving_clause(&args[4])?;
        }
        Ok(start)
    }

    fn decl_id(&mut self, stx: &Syntax) -> Result<()> {
        let id = stx.node("Lean.Parser.Command.declId", 2)?;
        self.ident(&id[0], 0)?;
        if id[1].list()?.is_empty() {
            Ok(())
        } else {
            let args = id[1].node("null", 3)?;
            self.universe_arguments(args, Context::body(0))
        }
    }

    fn declaration_attributes(&mut self, stx: &Syntax) -> Result<usize> {
        self.declaration_attributes_at(stx, 0)
    }

    fn declaration_attributes_at(&mut self, stx: &Syntax, base: usize) -> Result<usize> {
        let ctx = Context::body(base);
        let args = stx.node("Lean.Parser.Term.attributes", 3)?;
        let start = self.atom(&args[0], "@[", base)?;
        let mut role = Role::Tight;
        for attr in args[1].list()? {
            if matches!(attr, Syntax::Atom(text) if text == ",") {
                self.tight_atom(attr, ",", base)?;
                role = ctx.continuation();
            } else {
                let index = self.boundaries.len();
                self.grammar(attr, ctx)?;
                self.mark(index, role, base);
            }
        }
        self.tight_atom(&args[2], "]", base)?;
        Ok(start)
    }

    /// Formats a `declModifiers` node at `base`. Returns `(start, needs_line_break)`
    /// where `needs_line_break` is true when a doc comment or attribute block was
    /// emitted and no inline modifier followed it.
    fn decl_modifiers(
        &mut self,
        stx: &Syntax,
        base: usize,
        break_after_prefix: bool,
    ) -> Result<(usize, bool)> {
        let modifiers = stx.node("Lean.Parser.Command.declModifiers", 7)?;
        let start = self.boundaries.len();
        let line_role = if base == 0 {
            Role::Documentation
        } else {
            Role::Peer(base)
        };
        if let [doc] = modifiers[0].list()? {
            self.documentation(doc, "Lean.Parser.Command.docComment", "/--", base)?;
        } else {
            modifiers[0].empty()?;
        }
        let documented = self.boundaries.len() != start;
        let attributed = if let [attrs] = modifiers[1].list()? {
            let index = self.declaration_attributes_at(attrs, base)?;
            if documented && break_after_prefix {
                self.mark(index, line_role, base);
            }
            true
        } else {
            modifiers[1].empty()?;
            false
        };
        let inline_start = self.boundaries.len();
        for modifier in &modifiers[2..] {
            if let [item] = modifier.list()? {
                self.grammar(item, Context::body(base))?;
            } else {
                modifier.empty()?;
            }
        }
        let has_inline = self.boundaries.len() != inline_start;
        if break_after_prefix && (documented || attributed) && has_inline {
            self.mark(inline_start, line_role, base);
        }
        Ok((
            start,
            break_after_prefix && (documented || attributed) && !has_inline,
        ))
    }

    fn termination_suffix(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        let args = stx.node("Lean.Parser.Termination.suffix", 2)?;
        let ctx = Context::body(base);
        if let [hint] = args[0].list()? {
            let start = if hint.is("Lean.Parser.Termination.terminationBy?") {
                let parts = hint.node("Lean.Parser.Termination.terminationBy?", 1)?;
                self.atom(&parts[0], "termination_by?", base)?
            } else if hint.is("Lean.Parser.Termination.terminationBy") {
                let parts = hint.node("Lean.Parser.Termination.terminationBy", 4)?;
                let start = self.atom(&parts[0], "termination_by", base)?;
                if let [structural] = parts[1].list()? {
                    self.atom(structural, "structural", base)?;
                } else {
                    parts[1].empty()?;
                }
                if let [names, arrow] = parts[2].list()? {
                    for name in names.list()? {
                        let index = self.binder_name(name, base)?;
                        self.mark(index, ctx.continuation(), base);
                    }
                    self.atom(arrow, "=>", base)?;
                } else {
                    parts[2].empty()?;
                }
                self.term_after(&parts[3], ctx, ctx.continuation())?;
                start
            } else {
                self.fixpoint_suffix(hint, ctx)?
            };
            self.mark(start, Role::Peer(base), base);
        } else {
            args[0].empty()?;
        }
        if let [proof] = args[1].list()? {
            let parts = proof.node("Lean.Parser.Termination.decreasingBy", 2)?;
            let start = self.atom(&parts[0], "decreasing_by", base)?;
            self.mark(start, Role::Peer(base), base);
            self.tactic_sequence(&parts[1], base)?;
        } else {
            args[1].empty()?;
        }
        Ok(())
    }

    fn fixpoint_suffix(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        for (kind, keyword) in [
            (
                "Lean.Parser.Termination.partialFixpoint",
                "partial_fixpoint",
            ),
            (
                "Lean.Parser.Termination.inductiveFixpoint",
                "inductive_fixpoint",
            ),
            (
                "Lean.Parser.Termination.coinductiveFixpoint",
                "coinductive_fixpoint",
            ),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 2)?;
                let start = self.atom(&args[0], keyword, ctx.base)?;
                if let [monotonicity, proof] = args[1].list()? {
                    self.atom(monotonicity, "monotonicity", ctx.base)?;
                    self.term_after(proof, ctx, ctx.continuation())?;
                } else {
                    args[1].empty()?;
                }
                return Ok(start);
            }
        }
        Err(stx.unsupported())
    }

    fn let_rec_decl(&mut self, stx: &Syntax, ctx: Context) -> Result<usize> {
        let helper = stx.node("Lean.Parser.Term.letRecDecl", 4)?;
        let start = self.boundaries.len();
        let doc = if let [doc] = helper[0].list()? {
            Some(self.documentation(doc, "Lean.Parser.Command.docComment", "/--", ctx.base)?)
        } else {
            helper[0].empty()?;
            None
        };
        let attrs = if let [attrs] = helper[1].list()? {
            let index = self.declaration_attributes_at(attrs, ctx.base)?;
            if doc.is_some() {
                self.mark(index, Role::Peer(ctx.base), ctx.base);
            }
            Some(index)
        } else {
            helper[1].empty()?;
            None
        };
        let decl = &helper[2].node("Lean.Parser.Term.letDecl", 1)?[0];
        let equations = decl.is("Lean.Parser.Term.letEqnsDecl");
        let parts = if equations {
            decl.node("Lean.Parser.Term.letEqnsDecl", 4)?
        } else {
            decl.node("Lean.Parser.Term.letIdDecl", 5)?
        };
        let id = parts[0].node("Lean.Parser.Term.letId", 1)?;
        let name = self.ident(&id[0], ctx.base)?;
        if doc.is_some() || attrs.is_some() {
            self.mark(name, Role::Peer(ctx.base), ctx.base);
        }
        let header = Context {
            header: true,
            ..ctx
        };
        for binder in parts[1].list()? {
            let index = self.binder(binder, header)?;
            self.mark(index, header.continuation(), ctx.base);
        }
        self.optional_type(&parts[2], header)?;
        if equations {
            self.match_alternatives(&parts[3], ctx.base)?;
        } else {
            self.atom(&parts[3], ":=", ctx.base)?;
            self.term_after(&parts[4], ctx, ctx.continuation())?;
        }
        let trailing = !equations && Self::trailing_tactic_empty_sep(&parts[4]);
        self.termination_suffix(&helper[3], if trailing { ctx.base + 2 } else { ctx.base })?;
        Ok(start)
    }

    fn starts_with_col_ge(body: &Body) -> bool {
        match body {
            Body::Guard(Guard::ColGe) => true,
            Body::Seq(items) => items.first().is_some_and(Self::starts_with_col_ge),
            Body::Node(_, inner)
            | Body::Scope(_, inner)
            | Body::Atomic(inner)
            | Body::Forbid(_, inner)
            | Body::Unforbid(inner)
            | Body::Recover(inner) => Self::starts_with_col_ge(inner),
            _ => false,
        }
    }

    fn match_optional_param(
        &mut self,
        stx: &Syntax,
        parser_name: &str,
        ctx: Context,
    ) -> Result<()> {
        let [param] = stx.list()? else {
            return stx.empty();
        };
        let body = self
            .grammar
            .parsers
            .get(parser_name)
            .ok_or_else(|| param.unsupported())?;
        let start = self.boundaries.len();
        let mut state = GapState::new(true);
        let end = self.walk_body(body, std::slice::from_ref(param), 0, ctx, &mut state, 0)?;
        if end != 1 {
            return Err(param.unsupported());
        }
        if self.boundaries.len() > start {
            self.mark(start, ctx.continuation(), ctx.base);
        }
        Ok(())
    }

    fn has_trailing_empty_sep(stx: &Syntax) -> bool {
        stx.list().is_ok_and(|items| {
            items
                .last()
                .is_some_and(|last| last.is("null") && last.empty().is_ok())
        })
    }

    fn trailing_tactic_empty_sep(term: &Syntax) -> bool {
        let args = if term.is("Lean.Parser.Term.byTactic") {
            term.node("Lean.Parser.Term.byTactic", 2)
        } else if term.is("Lean.Parser.Term.byTactic'") {
            term.node("Lean.Parser.Term.byTactic'", 2)
        } else {
            return false;
        };
        args.ok()
            .and_then(|parts| parts[1].node("Lean.Parser.Tactic.tacticSeq", 1).ok())
            .and_then(|seq| seq[0].node("Lean.Parser.Tactic.tacticSeq1Indented", 1).ok())
            .is_some_and(|indented| Self::has_trailing_empty_sep(&indented[0]))
    }

    fn has_termination_suffix(stx: &Syntax) -> bool {
        stx.node("Lean.Parser.Termination.suffix", 2)
            .is_ok_and(|args| args[0].empty().is_err() || args[1].empty().is_err())
    }

    fn where_declarations(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        let [clause] = stx.list()? else {
            return stx.empty();
        };
        let args = clause.node("Lean.Parser.Term.whereDecls", 3)?;
        let start = self.atom(&args[0], "where", base)?;
        self.mark(start, Role::Peer(base), base);
        let ctx = Context::body(base + 2);
        let mut first = true;
        for helper in args[1].list()? {
            if helper.is("null") {
                helper.empty()?;
                continue;
            }
            if matches!(helper, Syntax::Atom(text) if text == ";") {
                self.tight_atom(helper, ";", ctx.base)?;
                continue;
            }
            let item_start = self.let_rec_decl(helper, ctx)?;
            self.block_row(item_start, base, first);
            first = false;
        }
        if let [finally] = args[2].list()? {
            self.where_finally(finally, base)
        } else {
            args[2].empty()
        }
    }

    fn where_finally(&mut self, stx: &Syntax, base: usize) -> Result<()> {
        let args = stx.node("Lean.Parser.Term.whereFinally", 3)?;
        let start = self.atom(&args[0], "finally", base)?;
        self.mark(start, Role::Peer(base), base);
        let mut first = true;
        if let [tactics] = args[1].list()? {
            let sequence = tactics.node("Lean.Parser.Tactic.tacticSeq", 1)?;
            let empty = sequence[0]
                .node("Lean.Parser.Tactic.tacticSeq1Indented", 1)
                .is_ok_and(|parts| parts[0].empty().is_ok());
            if !empty {
                self.tactic_sequence(tactics, base)?;
                first = false;
            }
        } else {
            args[1].empty()?;
        }
        for section in args[2].list()? {
            let parts = section.node("Lean.Parser.Term.whereFinallySubsection", 4)?;
            let start = self.atom(&parts[0], "|", base + 2)?;
            self.block_row(start, base, first);
            self.ident(&parts[1], base + 2)?;
            self.token(&parts[2], base + 2)?;
            self.tactic_sequence(&parts[3], base + 2)?;
            first = false;
        }
        Ok(())
    }

    fn declaration_value(&mut self, stx: &Syntax) -> Result<()> {
        if stx.is("Lean.Parser.Command.whereStructInst") {
            let body = stx.node("Lean.Parser.Command.whereStructInst", 3)?;
            self.atom(&body[0], "where", 0)?;
            self.record_fields(&body[1], Context::body(2), Role::Block(0), true)?;
            let trailing = body[1]
                .node("Lean.Parser.Term.structInstFields", 1)
                .is_ok_and(|args| Self::has_trailing_empty_sep(&args[0]));
            self.where_declarations(&body[2], if trailing { 2 } else { 0 })?;
        } else if stx.is("Lean.Parser.Command.declValEqns") {
            let args = stx.node("Lean.Parser.Command.declValEqns", 1)?;
            let eqns = args[0].node("Lean.Parser.Term.matchAltsWhereDecls", 3)?;
            self.match_alternatives(&eqns[0], 0)?;
            self.termination_suffix(&eqns[1], 0)?;
            self.where_declarations(&eqns[2], 0)?;
        } else {
            let value = stx.node("Lean.Parser.Command.declValSimple", 4)?;
            self.atom(&value[0], ":=", 0)?;
            self.term_after(&value[1], Context::body(0), Role::Flow(0))?;
            let trailing = Self::trailing_tactic_empty_sep(&value[1]);
            let has_term = Self::has_termination_suffix(&value[2]);
            self.termination_suffix(&value[2], if trailing && has_term { 2 } else { 0 })?;
            self.where_declarations(&value[3], if trailing && !has_term { 2 } else { 0 })?;
        }
        Ok(())
    }

    fn deriving_classes(&mut self, stx: &Syntax) -> Result<()> {
        let ctx = Context {
            base: 0,
            header: true,
        };
        for class in stx.list()? {
            if matches!(class, Syntax::Atom(text) if text == ",") {
                self.tight_atom(class, ",", ctx.base)?;
            } else {
                let parts = class.node("Lean.Parser.Command.derivingClass", 2)?;
                if let [open, expose, close] = parts[0].list()? {
                    let start = self.atom(open, "@[", ctx.base)?;
                    self.mark(start, ctx.continuation(), ctx.base);
                    self.tight_atom(expose, "expose", ctx.base)?;
                    self.tight_atom(close, "]", ctx.base)?;
                    self.term_after(&parts[1], ctx, Role::Attached)?;
                } else {
                    parts[0].empty()?;
                    self.term_after(&parts[1], ctx, ctx.continuation())?;
                }
            }
        }
        Ok(())
    }

    fn deriving_clause(&mut self, stx: &Syntax) -> Result<()> {
        if let [keyword, classes] = stx.list()? {
            let start = self.atom(keyword, "deriving", 0)?;
            self.mark(start, Role::Peer(0), 0);
            self.deriving_classes(classes)?;
        } else {
            stx.empty()?;
        }
        Ok(())
    }

    fn structure_parents(&mut self, stx: &Syntax) -> Result<()> {
        let ctx = Context {
            base: 0,
            header: true,
        };
        if let [extends] = stx.list()? {
            let args = extends.node("Lean.Parser.Command.extends", 3)?;
            self.atom(&args[0], "extends", 0)?;
            for parent in args[1].list()? {
                if matches!(parent, Syntax::Atom(text) if text == ",") {
                    self.tight_atom(parent, ",", 0)?;
                } else {
                    let parts = parent.node("Lean.Parser.Command.structParent", 2)?;
                    if let [name, colon] = parts[0].list()? {
                        let start = self.ident(name, 0)?;
                        self.mark(start, ctx.continuation(), 0);
                        self.atom(colon, ":", 0)?;
                    } else {
                        parts[0].empty()?;
                    }
                    self.term_after(&parts[1], ctx, ctx.continuation())?;
                }
            }
            self.optional_type(&args[2], ctx)?;
        } else {
            stx.empty()?;
        }
        Ok(())
    }

    fn optional_body_keyword(&mut self, stx: &Syntax) -> Result<()> {
        if let [keyword] = stx.list()? {
            self.token(keyword, 0)?;
        } else {
            stx.empty()?;
        }
        Ok(())
    }

    fn structure_field(&mut self, stx: &Syntax) -> Result<usize> {
        let ctx = Context::body(2);
        let (start, default) = if stx.is("Lean.Parser.Command.structSimpleBinder") {
            let parts = stx.node("Lean.Parser.Command.structSimpleBinder", 4)?;
            let (start, break_after) = self.decl_modifiers(&parts[0], ctx.base, true)?;
            let name = self.ident(&parts[1], ctx.base)?;
            if break_after {
                self.mark(name, Role::Peer(ctx.base), ctx.base);
            }
            self.signature(&parts[2], false, ctx.base)?;
            (start, Some(&parts[3]))
        } else {
            let (kind, open, close, explicit) =
                if stx.is("Lean.Parser.Command.structExplicitBinder") {
                    ("Lean.Parser.Command.structExplicitBinder", "(", ")", true)
                } else if stx.is("Lean.Parser.Command.structImplicitBinder") {
                    ("Lean.Parser.Command.structImplicitBinder", "{", "}", false)
                } else {
                    ("Lean.Parser.Command.structInstBinder", "[", "]", false)
                };
            let parts = stx.node(kind, if explicit { 6 } else { 5 })?;
            let (start, break_after) = self.decl_modifiers(&parts[0], ctx.base, true)?;
            let open_tok = self.atom(&parts[1], open, ctx.base)?;
            if break_after {
                self.mark(open_tok, Role::Peer(ctx.base), ctx.base);
            }
            for (i, name) in parts[2].list()?.iter().enumerate() {
                let name = self.ident(name, ctx.base)?;
                let role = if i == 0 {
                    Role::Tight
                } else {
                    Role::Header(ctx.base)
                };
                self.mark(name, role, ctx.base);
            }
            self.signature(&parts[3], !explicit, ctx.base)?;
            if explicit {
                self.structure_field_default(&parts[4], ctx)?;
            }
            self.tight_atom(&parts[if explicit { 5 } else { 4 }], close, ctx.base)?;
            (start, None)
        };
        if let Some(default) = default {
            self.structure_field_default(default, ctx)?;
        }
        Ok(start)
    }

    fn structure_field_default(&mut self, stx: &Syntax, ctx: Context) -> Result<()> {
        if let [default] = stx.list()? {
            if default.is("Lean.Parser.Term.binderTactic") {
                let args = default.node("Lean.Parser.Term.binderTactic", 3)?;
                self.atom(&args[0], ":=", ctx.base)?;
                self.atom(&args[1], "by", ctx.base)?;
                self.tactic_sequence(&args[2], ctx.base)?;
            } else {
                let args = default.node("Lean.Parser.Term.binderDefault", 2)?;
                self.atom(&args[0], ":=", ctx.base)?;
                self.term_after(&args[1], ctx, ctx.continuation())?;
            }
        } else {
            stx.empty()?;
        }
        Ok(())
    }

    fn computed_fields(&mut self, stx: &Syntax) -> Result<()> {
        let [fields] = stx.list()? else {
            return stx.empty();
        };
        let args = fields.node("Lean.Parser.Command.computedFields", 2)?;
        let start = self.atom(&args[0], "with", 0)?;
        self.mark(start, Role::Peer(0), 0);
        let header = Context {
            base: 2,
            header: true,
        };
        for (i, field) in args[1].list()?.iter().enumerate() {
            let parts = field.node("Lean.Parser.Command.computedField", 5)?;
            let (start, break_after) = self.decl_modifiers(&parts[0], header.base, true)?;
            let name = self.ident(&parts[1], header.base)?;
            self.block_row(start, 0, i == 0);
            if break_after {
                self.mark(name, Role::Peer(header.base), header.base);
            }
            self.atom(&parts[2], ":", header.base)?;
            self.term_after(&parts[3], header, header.continuation())?;
            self.match_alternatives(&parts[4], header.base)?;
        }
        Ok(())
    }

    fn extended_declaration(&mut self, stx: &Syntax) -> Result<usize> {
        for (kind, keyword, is_class) in [
            ("Lean.Parser.Command.inductive", "inductive", false),
            ("Lean.Parser.Command.coinductive", "coinductive", false),
            ("Lean.Parser.Command.classInductive", "class", true),
        ] {
            if !stx.is(kind) {
                continue;
            }
            let args = stx.node(kind, if is_class { 6 } else { 8 })?;
            let start = if is_class {
                let keywords = args[0].node("group", 2)?;
                let start = self.atom(&keywords[0], keyword, 0)?;
                self.atom(&keywords[1], "inductive", 0)?;
                start
            } else {
                self.atom(&args[0], keyword, 0)?
            };
            self.decl_id(&args[1])?;
            self.signature(&args[2], false, 0)?;
            self.optional_body_keyword(&args[3])?;
            for (i, ctor) in args[4].list()?.iter().enumerate() {
                let ctor = ctor.node("Lean.Parser.Command.ctor", 5)?;
                let doc = if let [doc] = ctor[0].list()? {
                    Some(self.documentation(doc, "Lean.Parser.Command.docComment", "/--", 2)?)
                } else {
                    ctor[0].empty()?;
                    None
                };
                let pipe = self.atom(&ctor[1], "|", 2)?;
                self.block_row(doc.unwrap_or(pipe), 0, i == 0);
                if doc.is_some() {
                    self.mark(pipe, Role::Peer(2), 2);
                }
                self.decl_modifiers(&ctor[2], 2, false)?;
                self.ident(&ctor[3], 2)?;
                self.signature(&ctor[4], false, 2)?;
            }
            if !is_class {
                self.computed_fields(&args[5])?;
            }
            let deriving = &args[if is_class { 5 } else { 6 }];
            self.deriving_clause(&deriving.node("Lean.Parser.Command.optDeriving", 1)?[0])?;
            if !is_class {
                args[7].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.structure") {
            let args = stx.node("Lean.Parser.Command.structure", 6)?;
            let keyword = if args[0].is("Lean.Parser.Command.classTk") {
                self.atom(
                    &args[0].node("Lean.Parser.Command.classTk", 1)?[0],
                    "class",
                    0,
                )?
            } else {
                self.atom(
                    &args[0].node("Lean.Parser.Command.structureTk", 1)?[0],
                    "structure",
                    0,
                )?
            };
            self.decl_id(&args[1])?;
            self.signature(&args[2], false, 0)?;
            self.structure_parents(&args[3])?;
            if let [where_kw, ctor, fields] = args[4].list()? {
                self.token(where_kw, 0)?;
                let mut first = true;
                if let [ctor] = ctor.list()? {
                    let parts = ctor.node("Lean.Parser.Command.structCtor", 4)?;
                    let (start, break_after) = self.decl_modifiers(&parts[0], 2, true)?;
                    let name = self.ident(&parts[1], 2)?;
                    self.block_row(start, 0, first);
                    if break_after {
                        self.mark(name, Role::Peer(2), 2);
                    }
                    first = false;
                    let ctx = Context {
                        base: 2,
                        header: true,
                    };
                    for binder in parts[2].list()? {
                        let start = self.binder(binder, ctx)?;
                        self.mark(start, ctx.continuation(), ctx.base);
                    }
                    self.atom(&parts[3], "::", 2)?;
                } else {
                    ctor.empty()?;
                }
                let fields = fields.node("Lean.Parser.Command.structFields", 1)?;
                for field in fields[0].list()? {
                    let start = self.structure_field(field)?;
                    self.block_row(start, 0, first);
                    first = false;
                }
            } else {
                args[4].empty()?;
            }
            self.deriving_clause(&args[5].node("Lean.Parser.Command.optDeriving", 1)?[0])?;
            return Ok(keyword);
        }
        let args = stx.node("Lean.Parser.Command.instance", 6)?;
        let start = self.boundaries.len();
        self.grammar(&args[0], Context::body(0))?;
        self.atom(&args[1], "instance", 0)?;
        if let [prio] = args[2].list()? {
            let parts = prio.node("Lean.Parser.Command.namedPrio", 5)?;
            self.atom(&parts[0], "(", 0)?;
            self.tight_atom(&parts[1], "priority", 0)?;
            self.atom(&parts[2], ":=", 0)?;
            self.bundled_category("prio", &parts[3], Context::body(0), false)?;
            self.tight_atom(&parts[4], ")", 0)?;
        } else {
            args[2].empty()?;
        }
        if let [name] = args[3].list()? {
            self.decl_id(name)?;
        } else {
            args[3].empty()?;
        }
        self.signature(&args[4], true, 0)?;
        self.declaration_value(&args[5])?;
        Ok(start)
    }

    fn documentation(
        &mut self,
        stx: &Syntax,
        kind: &str,
        opener: &str,
        base: usize,
    ) -> Result<usize> {
        let args = stx.node(kind, 2)?;
        if args[1].is("Lean.Parser.Command.commentBody") {
            let body = args[1].node("Lean.Parser.Command.commentBody", 2)?;
            if !matches!(&body[0], Syntax::Atom(_))
                || !matches!(&body[1], Syntax::Atom(text) if text == "-/")
            {
                return Err(args[1].unsupported());
            }
        } else if !self.extensions.handles_documentation(stx, kind, opener) {
            return Err(args[1].unsupported());
        }
        self.atom(&args[0], opener, base)
    }

    fn command(&mut self, stx: &Syntax) -> Result<usize> {
        if stx.is("Lean.Parser.Command.in") {
            let args = stx.node("Lean.Parser.Command.in", 3)?;
            let start = self.command(&args[0])?;
            self.atom(&args[1], "in", 0)?;
            let nested = self.command(&args[2])?;
            self.mark(nested, Role::Peer(0), 0);
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.moduleDoc") {
            return self.documentation(stx, "Lean.Parser.Command.moduleDoc", "/-!", 0);
        }
        if stx.is("Lean.Parser.Command.addDocString") {
            let args = stx.node("Lean.Parser.Command.addDocString", 3)?;
            let start = self.documentation(&args[0], "Lean.Parser.Command.docComment", "/--", 0)?;
            let keyword = self.atom(&args[1], "add_decl_doc", 0)?;
            self.mark(keyword, Role::Documentation, 0);
            self.ident(&args[2], 0)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.grindPattern") {
            let args = stx.node("Lean.Parser.Command.grindPattern", 7)?;
            let ctx = Context::body(0);
            let start = self.boundaries.len();
            self.grammar(&args[0], ctx)?;
            self.atom(&args[1], "grind_pattern", 0)?;
            if let [open, tag, close] = args[2].list()? {
                self.atom(open, "[", 0)?;
                let tag = self.ident(tag, 0)?;
                self.mark(tag, Role::Tight, 0);
                self.tight_atom(close, "]", 0)?;
            } else {
                args[2].empty()?;
            }
            self.ident(&args[3], 0)?;
            self.atom(&args[4], "=>", 0)?;
            self.term_list(&args[5], ctx, ctx.continuation())?;
            if let [cnstrs] = args[6].list()? {
                let parts = cnstrs.node("Lean.Parser.Command.grindPatternCnstrs", 2)?;
                let where_kw = self.atom(&parts[0], "where", 0)?;
                self.mark(where_kw, Role::Peer(0), 0);
                let cnstr_body = self
                    .grammar
                    .parsers
                    .get("Lean.Parser.Command.grindPatternCnstr")
                    .ok_or_else(|| cnstrs.unsupported())?;
                for (i, cnstr) in parts[1].list()?.iter().enumerate() {
                    let row = self.boundaries.len();
                    let mut state = GapState::new(true);
                    let end = self.walk_body(
                        cnstr_body,
                        std::slice::from_ref(cnstr),
                        0,
                        Context::body(2),
                        &mut state,
                        0,
                    )?;
                    if end != 1 {
                        return Err(cnstr.unsupported());
                    }
                    self.block_row(row, 0, i == 0);
                }
            } else {
                args[6].empty()?;
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.declaration") {
            return self.declaration(stx);
        }
        if stx.is("Lean.Parser.Command.initialize") {
            let args = stx.node("Lean.Parser.Command.initialize", 4)?;
            let (mod_start, needs_break) = self.decl_modifiers(&args[0], 0, true)?;
            let had_modifiers = self.boundaries.len() != mod_start;
            let keyword = args[1].node("Lean.Parser.Command.initializeKeyword", 1)?;
            if !matches!(&keyword[0], Syntax::Atom(kw) if kw == "initialize" || kw == "builtin_initialize")
            {
                return Err(keyword[0].unsupported());
            }
            let kw_start = self.token(&keyword[0], 0)?;
            if needs_break {
                self.mark(kw_start, Role::Documentation, 0);
            }
            if let [name, ty, arrow] = args[2].list()? {
                self.ident(name, 0)?;
                let ty = ty.node("Lean.Parser.Term.typeSpec", 2)?;
                self.atom(&ty[0], ":", 0)?;
                self.term_after(
                    &ty[1],
                    Context {
                        base: 0,
                        header: true,
                    },
                    Role::Header(0),
                )?;
                self.token(arrow, 0)?;
            } else {
                args[2].empty()?;
            }
            self.do_sequence(&args[3], 0)?;
            return Ok(if had_modifiers { mod_start } else { kw_start });
        }
        if stx.is("Lean.Parser.Command.eval") {
            let args = stx.node("Lean.Parser.Command.eval", 2)?;
            let start = self.atom(&args[0], "#eval", 0)?;
            self.term_after(&args[1], Context::body(0), Role::Flow(0))?;
            return Ok(start);
        }
        if stx.is("Lean.runCmd") {
            let args = stx.node("Lean.runCmd", 2)?;
            let start = self.atom(&args[0], "run_cmd", 0)?;
            self.do_sequence(&args[1], 0)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.attribute") {
            let args = stx.node("Lean.Parser.Command.attribute", 5)?;
            let start = self.atom(&args[0], "attribute", 0)?;
            self.grammar_children(&args[1..4], Context::body(0))?;
            for name in args[4].list()? {
                let index = self.ident(name, 0)?;
                self.mark(index, Role::Flow(0), 0);
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.set_option") {
            let args = stx.node("Lean.Parser.Command.set_option", 4)?;
            let start = self.atom(&args[0], "set_option", 0)?;
            self.ident(&args[1], 0)?;
            args[2].empty()?;
            self.grammar(&args[3], Context::body(0))?;
            return Ok(start);
        }
        for (kind, keyword) in [
            ("Lean.Parser.Command.include", "include"),
            ("Lean.Parser.Command.omit", "omit"),
        ] {
            if stx.is(kind) {
                let args = stx.node(kind, 2)?;
                let start = self.atom(&args[0], keyword, 0)?;
                let ctx = Context::body(0);
                for binder in args[1].list()? {
                    let index = self.binder(binder, ctx)?;
                    self.mark(index, ctx.continuation(), 0);
                }
                return Ok(start);
            }
        }
        if stx.is("Lean.Parser.Command.export") {
            let args = stx.node("Lean.Parser.Command.export", 5)?;
            let start = self.atom(&args[0], "export", 0)?;
            self.ident(&args[1], 0)?;
            self.atom(&args[2], "(", 0)?;
            for (i, name) in args[3].list()?.iter().enumerate() {
                let token = self.ident(name, 0)?;
                self.mark(token, if i == 0 { Role::Tight } else { Role::Flow(0) }, 0);
            }
            self.tight_atom(&args[4], ")", 0)?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.mutual") {
            let args = stx.node("Lean.Parser.Command.mutual", 3)?;
            let start = self.atom(&args[0], "mutual", 0)?;
            for (i, decl) in args[1].list()?.iter().enumerate() {
                let first = self.declaration(decl)?;
                for boundary in &mut self.boundaries[first..] {
                    boundary.base += 2;
                    boundary.role = match boundary.role {
                        Role::Flow(n) => Role::Flow(n + 2),
                        Role::Header(n) => Role::Header(n + 2),
                        Role::Block(n) => Role::Block(n + 2),
                        Role::Peer(n) => Role::Peer(n + 2),
                        Role::Documentation => Role::Peer(2),
                        role => role,
                    };
                }
                self.block_row(first, 0, i == 0);
            }
            let end = self.atom(&args[2], "end", 0)?;
            self.mark(end, Role::Peer(0), 0);
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.universe") {
            let args = stx.node("Lean.Parser.Command.universe", 2)?;
            let start = self.atom(&args[0], "universe", 0)?;
            for name in args[1].list()? {
                let index = self.ident(name, 0)?;
                self.mark(index, Role::Header(0), 0);
            }
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.deriving") {
            let args = stx.node("Lean.Parser.Command.deriving", 6)?;
            let start = self.atom(&args[0], "deriving", 0)?;
            if let [modifier] = args[1].list()? {
                self.atom(modifier, "noncomputable", 0)?;
            } else {
                args[1].empty()?;
            }
            self.atom(&args[2], "instance", 0)?;
            self.deriving_classes(&args[3])?;
            self.atom(&args[4], "for", 0)?;
            let ctx = Context {
                base: 0,
                header: true,
            };
            self.term_list(&args[5], ctx, ctx.continuation())?;
            return Ok(start);
        }
        if stx.is("Lean.Parser.Command.variable") {
            let args = stx.node("Lean.Parser.Command.variable", 3)?;
            let start = self.boundaries.len();
            self.grammar(&args[0], Context::body(0))?;
            self.atom(&args[1], "variable", 0)?;
            let ctx = Context {
                base: 0,
                header: true,
            };
            for binder in args[2].list()? {
                let index = self.binder(binder, ctx)?;
                self.mark(index, ctx.continuation(), 0);
            }
            return Ok(start);
        }
        let start = self.boundaries.len();
        let Syntax::Node { kind, children } = stx else {
            return Err(stx.unsupported());
        };
        if [
            "Lean.Parser.Command.namespace",
            "Lean.Parser.Command.section",
            "Lean.Parser.Command.end",
            "Lean.Parser.Command.open",
        ]
        .iter()
        .any(|name| kind.is(name))
        {
            for child in children {
                self.grammar(
                    child,
                    Context {
                        base: 0,
                        header: false,
                    },
                )?;
            }
            return Ok(start);
        }
        self.bundled_category("command", stx, Context::body(0), true)
    }
}

pub(crate) fn classify(
    tree: &Syntax,
    token_count: usize,
    grammar: &Grammar,
    extensions: &Extensions,
) -> Result<Vec<Boundary>> {
    let module = tree.node("Lean.Parser.Module.module", 2)?;
    let header = module[0].node("Lean.Parser.Module.header", 3)?;
    let mut classifier = Classifier {
        boundaries: Vec::new(),
        grammar,
        extensions,
    };
    for (part, keyword, kind) in [
        (&header[0], "module", "Lean.Parser.Module.moduleTk"),
        (&header[1], "prelude", "Lean.Parser.Module.prelude"),
    ] {
        if !part.list()?.is_empty() {
            for token in part.list()? {
                let start = classifier.atom(&token.node(kind, 1)?[0], keyword, 0)?;
                classifier.mark(start, Role::Import, 0);
            }
        }
    }
    for import in header[2].list()? {
        let args = import.node("Lean.Parser.Module.import", 6)?;
        let start = classifier.boundaries.len();
        for token in &args[..2] {
            classifier.grammar(
                token,
                Context {
                    base: 0,
                    header: false,
                },
            )?;
        }
        classifier.atom(&args[2], "import", 0)?;
        classifier.grammar(
            &args[3],
            Context {
                base: 0,
                header: false,
            },
        )?;
        classifier.ident(&args[4], 0)?;
        args[5].empty()?;
        classifier.mark(start, Role::Import, 0);
    }
    let commands = module[1].list()?;
    let Some((eof, commands)) = commands.split_last() else {
        return Err(tree.unsupported());
    };
    if !matches!(&eof.node("Lean.Parser.Command.eoi", 1)?[0], Syntax::Atom(text) if text.is_empty())
    {
        return Err(eof.unsupported());
    }
    for (index, command) in commands.iter().enumerate() {
        let start = classifier.command(command).map_err(|error| {
            Error::new(
                error.kind,
                format!("command {}: {}", index + 1, error.message),
            )
        })?;
        classifier.mark(start, Role::Command, 0);
    }
    if classifier.boundaries.len() != token_count {
        return Err(Error::new(
            ErrorKind::Frontend,
            "role classifier did not consume every source token",
        ));
    }
    if let Some(first) = classifier.boundaries.first_mut() {
        first.role = Role::FileStart;
    }
    classifier.boundaries.push(Boundary {
        role: Role::FileEnd,
        base: 0,
    });
    Ok(classifier.boundaries)
}
