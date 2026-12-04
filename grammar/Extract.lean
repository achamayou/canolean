import Lean
import Std
import Lake

/-!
Writes `grammar/lean.grammar` and `grammar/lean.vocabulary`; the formats are
described in `grammar/FORMAT.md`. Run from the repository root: `lean grammar/Extract.lean`.
-/

-- The syntax that `bridge/Frontend.lean` installs at run time (`loadHeader`), so that it is
-- extracted with the rest. These four declarations must be kept in sync with that file.
syntax:25 (name := canoleanEquiv) term:25 " ≃ " term:26 : term
syntax (name := canoleanTop) "⊤" : term
syntax:max (name := canoleanCoeFunction) "(" "↑" ")" : term
syntax (name := canoleanCongrBang) "congr!" Lean.Parser.Tactic.optConfig (ppSpace num)? : tactic

open Lean Meta

namespace Extract

inductive SExp where
  | atom (s : String)
  | str (s : String)
  | list (xs : Array SExp)
  deriving Inhabited

namespace SExp

partial def render : SExp → String
  | atom s => s
  | str s => Json.renderString s
  | list xs => "(" ++ " ".intercalate (xs.map render).toList ++ ")"

def app (head : String) (args : Array SExp := #[]) : SExp := list (#[atom head] ++ args)
def ofName (n : Name) : SExp := str (n.toString (escape := false))
def unknown (what : String) : SExp := app "unknown" #[str what]

def head? : SExp → Option String
  | list xs => match xs[0]? with
    | some (atom h) => some h
    | _ => none
  | _ => none

/-- Builds `(head args...)`; `seq` and `alt` are flattened and `eps` is the unit of `seq`. -/
def mk (head : String) (args : Array SExp) : SExp :=
  if head != "seq" && head != "alt" then app head args else
    let args := args.flatMap fun x => match x with
      | list ys => if x.head? == some head then ys.extract 1 ys.size else #[x]
      | _ => #[x]
    let args := if head == "seq" then args.filter (·.head? != some "eps") else args
    match args with
    | #[] => app "eps"
    | #[x] => x
    | _ => app head args

/-- All sub-forms, including the form itself. -/
partial def subforms (x : SExp) (acc : Array SExp := #[]) : Array SExp :=
  match x with
  | list xs => xs.foldl (fun acc y => y.subforms acc) (acc.push x)
  | _ => acc

end SExp

/-- An argument of an output form, read from the combinator argument at the given position. -/
inductive Arg where
  | parser (i : Nat)
  | name (i : Nat)
  | nat (i : Nat)
  | str (i : Nat)
  /-- A string, trimmed the way `symbol` trims it. -/
  | sym (i : Nat)
  | bool (i : Nat)
  /-- A fixed argument. -/
  | lit (x : SExp)

def Arg.atom (s : String) : Arg := .lit (.atom s)

def Arg.index? : Arg → Option Nat
  | parser i | name i | nat i | str i | sym i | bool i => some i
  | lit _ => none

/-- One atom of raw source text, read by a function instead of the token table. -/
def raw : SExp := .app "raw"

open Arg in
/--
Combinators with a form of their own: the head of the form and its arguments. Private
declarations are listed under their user-facing name.
-/
def rules : List (Name × String × Array Arg) := [
  (``Parser.andthen, "seq", #[parser 0, parser 1]),
  (``Parser.orelse, "alt", #[parser 0, parser 1]),
  (``Parser.node, "node", #[name 0, parser 1]),
  (``Parser.leadingNode, "lead", #[name 0, nat 1, parser 2]),
  (``Parser.trailingNode, "trail", #[name 0, nat 1, nat 2, parser 3]),
  (``Parser.optionalNoAntiquot, "opt", #[parser 0]),
  (``Parser.manyNoAntiquot, "many", #[parser 0]),
  (``Parser.many1NoAntiquot, "many1", #[parser 0]),
  (``Parser.many1Unbox, "many1Unbox", #[parser 0]),
  (``Parser.sepBy, "sepBy", #[parser 0, sym 1, parser 2, bool 3]),
  (``Parser.sepBy1, "sepBy1", #[parser 0, sym 1, parser 2, bool 3]),
  (``Parser.atomic, "atomic", #[parser 0]),
  (``Parser.lookahead, "lookahead", #[parser 0]),
  (``Parser.notFollowedBy, "notFollowedBy", #[parser 0]),
  (``Parser.withPosition, "scope", #[atom "position", parser 0]),
  (``Parser.withoutPosition, "scope", #[atom "noPosition", parser 0]),
  (``Parser.withPositionAfterLinebreak, "scope", #[atom "positionAfterLinebreak", parser 0]),
  -- The parser runs with the scoped syntax of the namespaces that the `open` before it names.
  (``Parser.withOpen, "scope", #[atom "open", parser 0]),
  (``Parser.withOpenDecl, "scope", #[atom "open", parser 0]),
  -- Where the parser fails, a hand-written function skips ahead and parsing goes on.
  (``Parser.recover, "recover", #[parser 0]),
  (``Parser.recover', "recover", #[parser 0]),
  -- Fails or not by the kind of the preceding node, whatever the layout.
  (``Parser.checkStackTop, "check", #[]),
  (``Parser.withForbidden, "forbid", #[str 0, parser 1]),
  (``Parser.withoutForbidden, "unforbid", #[parser 0]),
  (``Parser.categoryParser, "cat", #[name 0, nat 1]),
  (``Parser.checkPrec, "checkPrec", #[nat 0]),
  (``Parser.checkLhsPrec, "checkLhsPrec", #[nat 0]),
  (``Parser.setLhsPrec, "setLhsPrec", #[nat 0]),
  (``Parser.pushNone, "pushNone", #[]),
  (``Parser.eoi, "eoi", #[]),
  (``Parser.error, "error", #[str 0]),
  (``Parser.errorAtSavedPos, "error", #[str 0]),
  -- Guards.
  (``Parser.checkWsBefore, "guard", #[atom "ws"]),
  (``Parser.checkNoWsBefore, "guard", #[atom "noWs"]),
  (``Parser.checkLinebreakBefore, "guard", #[atom "linebreak"]),
  (``Parser.checkColGt, "guard", #[atom "colGt"]),
  (``Parser.checkColGe, "guard", #[atom "colGe"]),
  (``Parser.checkColEq, "guard", #[atom "colEq"]),
  (``Parser.checkLineEq, "guard", #[atom "lineEq"]),
  -- Fails if the previous token has no trailing whitespace and the next character is `:`.
  -- Unlike `checkNoWsBefore`, it does not look past an empty node for the previous token.
  (``Parser.checkNoImmediateColon, "notFollowedBy",
    #[lit (.app "seq" #[.app "guard" #[.atom "noWs"], .app "rawCh" #[.str ":"]])]),
  -- Tokens.
  (``Parser.symbolNoAntiquot, "sym", #[sym 0]),
  (``Parser.nonReservedSymbolNoAntiquot, "nonReserved", #[sym 0]),
  (``Parser.unicodeSymbolNoAntiquot, "unicode", #[sym 0, sym 1]),
  (``Parser.Command.docCommentOpen, "sym", #[str 0]),
  (``Parser.identNoAntiquot, "tok", #[atom "ident"]),
  (``Parser.ident, "tok", #[atom "ident"]),
  (``Parser.numLitNoAntiquot, "tok", #[atom "num"]),
  (``Parser.numLit, "tok", #[atom "num"]),
  (``Parser.strLitNoAntiquot, "tok", #[atom "str"]),
  (``Parser.strLit, "tok", #[atom "str"]),
  (``Parser.charLitNoAntiquot, "tok", #[atom "char"]),
  (``Parser.charLit, "tok", #[atom "char"]),
  (``Parser.nameLitNoAntiquot, "tok", #[atom "name"]),
  (``Parser.nameLit, "tok", #[atom "name"]),
  (``Parser.scientificLitNoAntiquot, "tok", #[atom "scientific"]),
  (``Parser.scientificLit, "tok", #[atom "scientific"]),
  (``Parser.fieldIdx, "tok", #[atom "fieldIdx"]),
  (``Parser.rawIdentNoAntiquot, "tok", #[atom "rawIdent"]),
  (``Parser.rawIdent, "tok", #[atom "rawIdent"]),
  (``Parser.hygieneInfoNoAntiquot, "tok", #[atom "hygieneInfo"]),
  (``Parser.hygieneInfo, "tok", #[atom "hygieneInfo"]),
  (``Parser.hexnumNoAntiquot, "tok", #[atom "hexnum"]),
  (``Parser.hexnum, "tok", #[atom "hexnum"]),
  -- Functions that push raw atoms: the text of a comment and then its `-/`, and a token node.
  (``Parser.Command.commentBodyFn, "seq", #[lit raw, lit raw]),
  (`Lean.Html.Syntax.parseFirstMany, "node", #[name 0, lit raw]),
  -- Parser functions.
  (``Parser.nodeFn, "node", #[name 0, parser 1]),
  (``Parser.interpolatedStrFn, "interpolatedStr", #[parser 0]),
  (`Lean.Doc.Parser.matchingDelimiterLengths, "seq", #[parser 0, parser 2, parser 0]),
  -- A parser chosen by an option is either one.
  (``Doc.Parser.ifVerso, "alt", #[parser 0, parser 1]),
  (``Doc.Parser.ifVersoModuleDocs, "alt", #[parser 0, parser 1]),
  -- The constructors of `ParserDescr`, as `compileParserDescr` interprets them.
  (``ParserDescr.node, "lead", #[name 0, nat 1, parser 2]),
  (``ParserDescr.trailingNode, "trail", #[name 0, nat 1, nat 2, parser 3]),
  (``ParserDescr.nodeWithAntiquot, "node", #[name 1, parser 2]),
  (``ParserDescr.sepBy, "sepBy", #[parser 0, sym 1, parser 2, bool 3]),
  (``ParserDescr.sepBy1, "sepBy1", #[parser 0, sym 1, parser 2, bool 3]),
  (``ParserDescr.symbol, "sym", #[sym 0]),
  (``ParserDescr.nonReservedSymbol, "nonReserved", #[sym 0]),
  (``ParserDescr.unicodeSymbol, "unicode", #[sym 0, sym 1]),
  (``ParserDescr.cat, "cat", #[name 0, nat 1]),
  -- Parsers that always succeed, consume nothing and push nothing: pretty-printer hints.
  (``Parser.skip, "eps", #[]),
  (``Parser.ppHardSpace, "eps", #[]),
  (``Parser.ppSpace, "eps", #[]),
  (``Parser.ppLine, "eps", #[]),
  (``Parser.ppAllowUngrouped, "eps", #[]),
  (``Parser.ppHardLineUnlessUngrouped, "eps", #[])]

/--
Wrappers left out, with the position of the parser they wrap.

Caching, expected-token lists, tracing and the quotation depth change neither what a parser reads
nor the nodes it produces.

`withSetOption` and `withSetOptionValue` set an option for the syntax after `set_option … in`.
The parsers of the bundled libraries look at three. `internal.parseQuotWithCurrentStage` chooses
whether a quotation is parsed by the compiled parsers or by interpreting their declarations,
which are the same parsers. `doc.verso` and `doc.verso.module` choose between the two parsers of
a documentation comment (`ifVerso`, `ifVersoModuleDocs`). The skeleton lists both, and the one
that reads markup is not described, so a module in which Lean took it gets no rules. Beyond that,
the options only go to the interpreter and to the lookup of a parser by name in `parserOfStack`,
which is not described either.

The antiquotation wrappers do change what is read, but only where `$` is followed by something
other than whitespace: every antiquotation parser reads a `$` and then requires that no whitespace
follows it. The formatter's rules keep whitespace after every `$`, which leaves these wrappers
without effect.
-/
def dropped : List (Name × Nat) := [
  (``Parser.withAntiquotFn, 1),
  (``Parser.withAntiquotSuffixSplice, 1),
  (``Parser.tokenWithAntiquot, 0),
  (``Parser.withCache, 1),
  (``Parser.withResetCache, 0),
  (``Parser.setExpected, 1),
  (``Parser.incQuotDepth, 0),
  (``Parser.decQuotDepth, 0),
  (``Parser.suppressInsideQuot, 0),
  (``Parser.evalInsideQuot, 1),
  (``Parser.dbgTraceState, 1),
  (``Parser.withSetOption, 0),
  (``Parser.withSetOptionValue, 0),
  (``Parser.adaptUncacheableContextFn, 1)]

/-- Helpers that define a combinator, which is the one to name when it is not understood. -/
def builders : List Name := [``Parser.withFn, ``Parser.adaptCacheableContext]

def isParserType (type : Expr) : Bool :=
  [``Parser.Parser, ``Parser.TrailingParser, ``ParserDescr, ``TrailingParserDescr].any type.isConstOf

/-- Evaluates a closed term: by reduction if that reaches a literal, by compiling it otherwise. -/
unsafe def evalImpl (α : Type) [ReduceEval α] (type : Expr) (e : Expr) : MetaM α := do
  try reduceEval e catch _ => evalExpr α type e

def evalName (e : Expr) : MetaM Name := unsafe evalImpl Name (mkConst ``Name) e
def evalNat (e : Expr) : MetaM Nat := unsafe evalImpl Nat (mkConst ``Nat) e
def evalStr (e : Expr) : MetaM String := unsafe evalImpl String (mkConst ``String) e
def evalBool (e : Expr) : MetaM Bool := unsafe evalImpl Bool (mkConst ``Bool) e
def evalChar (e : Expr) : MetaM Char := unsafe evalExpr Char (mkConst ``Char) e
def evalStrs (e : Expr) : MetaM (Array String) :=
  unsafe evalExpr (Array String) (mkApp (mkConst ``Array [.zero]) (mkConst ``String)) e

/-- Applies the default values of the remaining optional parameters. -/
partial def applyDefaults (e : Expr) : MetaM Expr := do
  match ← inferType e with
  | .forallE _ d _ _ => if d.isOptParam then applyDefaults (mkApp e d.appArg!) else return e
  | _ => return e

structure Context where
  /-- The declaration being translated. -/
  root : Name
  /-- Maps a parser function `f` to the declaration defined as `{ fn := f }`. -/
  owners : Std.HashMap Name Name
  /-- Variables that stand for parser arguments that are already translated. -/
  args : Std.HashMap FVarId SExp := {}

abbrev M := ReaderT Context MetaM

/--
Translates a term that denotes a parser: a `Parser`, the `ParserFn` of one, or a `ParserDescr`.
Only the head constant is inspected: a known combinator becomes a form, a nullary parser constant
becomes a reference, and any other definition is unfolded one step. `blame` is what to report if
a hand-written parser function is not understood: the combinator it defines, when there is one.
-/
partial def tr (e : Expr) (blame : Option String := none) (depth : Nat := 0) : M SExp := do
  let next (e : Expr) (blame := blame) : M SExp := tr e blame (depth + 1)
  let ctx ← read
  let unknown (_ : Unit) := SExp.unknown (blame.getD (ctx.root.toString (escape := false)))
  -- `p.fn` stands for `p`. This comes first, because reducing the projection would unfold `p`.
  if let .proj ``Parser.Parser 1 p := e.consumeMData then return ← next p none
  -- `whnfCore` does not unfold definitions, so a parser is never reduced to its `Parser.mk`. It
  -- does reduce the instance projections behind `>>` and `<|>`, apply the `fun _ => q` on the
  -- right of `>>` to `()`, substitute `let`s, and reduce an `if` or `match` on a literal.
  let e ← whnfCore e
  if let .fvar x := e then
    if let some s := ctx.args[x]? then return s
  if e.isLambda then
    -- A `ParserFn` written out: `fun c s => s` does nothing, and `fun c s => f c s` is `f`.
    let e ← lambdaTelescope e fun xs b => do mkLambdaFVars xs (← whnfCore b)
    if e matches .lam _ _ (.lam _ _ (.bvar 0) _) _ then return .app "eps"
    return ← if e.eta.isLambda then pure (unknown ()) else next e.eta
  let .const c us := e.getAppFn | return unknown ()
  let a := e.getAppArgs
  let text := c.toString (escape := false)
  if depth > 256 then return .unknown s!"depth limit at {text}"
  -- The arguments of a parser are on their own; those of a parser function share its blame.
  let type := (← getConstInfo c).type
  let isParser := isParserType type.getForallBody
  let sub (e : Expr) : M SExp := next e (if isParser then none else blame)
  match c, a.size with
  | ``Parser.Parser.mk, 2 =>
    return ← next a[1]! (blame <|> a[1]!.getAppFn.constName?.map (·.toString (escape := false)))
  | ``Parser.Parser.fn, 1 => return ← next a[0]! none
  | ``ParserDescr.parser, 1 => return ← next (← applyDefaults (mkConst (← evalName a[0]!))) none
  | ``ParserDescr.const, 1 | ``ParserDescr.unary, 2 | ``ParserDescr.binary, 3 =>
    -- As `compileParserDescr` does, but with the declaration behind the alias, applied to
    -- variables that stand for the translated arguments.
    let alias ← evalName a[0]!
    let some info := (← Parser.parserAliases2infoRef.get).find? alias
      | return .unknown s!"alias {alias}"
    let args ← (a.extract 1 a.size).mapM sub
    let type := mkConst ``Parser.Parser
    return ← withLocalDeclsD (args.map fun _ => (`p, fun _ => pure type)) fun xs =>
      withReader (fun ctx => { ctx with
          args := (xs.zip args).foldl (fun m (x, s) => m.insert x.fvarId! s) ctx.args }) do
        next (← applyDefaults (mkAppN (mkConst info.declName) xs)) none
  | ``Parser.withForbiddens, 3 =>
    return .app "forbid" #[.str (" ".intercalate (← evalStrs a[0]!).toList), ← sub a[1]!]
  -- A raw atom. If it does not take the whitespace after it, that whitespace belongs to the next
  -- parser, which the format can only say for a single character.
  | ``Parser.rawCh, 2 =>
    if ← evalBool a[1]! then return raw
    return .app "rawCh" #[.str (toString (← evalChar a[0]!))]
  | ``Parser.rawFn, 2 => return if ← evalBool a[1]! then raw else unknown ()
  | _, _ => pure ()
  let key := privateToUserName c
  if let some i := dropped.lookup key then
    if h : i < a.size then return ← sub a[i]
  if let some (head, spec) := rules.lookup key then
    if spec.all (·.index?.all (· < a.size)) then
      return .mk head (← spec.mapM fun
        | .parser i => sub a[i]!
        | .name i => return .ofName (← evalName a[i]!)
        | .nat i => return .atom (toString (← evalNat a[i]!))
        | .str i => return .str (← evalStr a[i]!)
        | .sym i => return .str (← evalStr a[i]!).trimAscii.copy
        | .bool i => return .atom (toString (← evalBool a[i]!))
        | .lit x => return x)
  -- A recursive `partial def` is an opaque constant next to a `_unsafe_rec` definition, which has
  -- the body and refers to the recursive functions of its `mutual` block in that form.
  let base := (Compiler.isUnsafeRecName? c).getD c
  if a.isEmpty && base != ctx.root then
    if isParserType type then return .app "ref" #[.ofName c]
    if let some owner := ctx.owners[base]? then
      if owner != ctx.root then return .app "ref" #[.ofName owner]
  let impl := Compiler.mkUnsafeRecName base
  let e := if (← getEnv).contains impl then mkAppN (.const impl us) a else e
  let some e ← unfoldDefinition? e | return .unknown text
  next e (if isParser && !builders.contains c then some text else blame)

/-- The scalar ranges on which `p` holds, as a flat list of first and last scalars. -/
def ranges (p : Char → Bool) : Array SExp := Id.run do
  let mut out := #[]
  let mut start : Option Nat := none
  for n in [0:0x110000] do
    let holds := (n < 0xD800 || 0xDFFF < n) && p (Char.ofNat n)
    match start, holds with
    | none, true => start := some n
    | some first, false =>
      out := (out.push (.atom (toString first))).push (.atom (toString (n - 1)))
      start := none
    | _, _ => pure ()
  if let some first := start then
    out := (out.push (.atom (toString first))).push (.atom (toString 0x10FFFF))
  return out

/--
The tokens under which Lean indexes a category member: the parser is run only when the next
token is one of them. A member that Lean cannot index is run whatever the next token is.
-/
def indexOf (categories : Parser.ParserCategories) (decl : Name) : MetaM SExp := do
  let (_, parser) ← (Parser.mkParserOfConstant categories decl).run { env := ← getEnv, opts := {} }
  match parser.info.firstTokens with
  | .tokens tks | .optTokens tks =>
    let tks := tks.toArray.qsort (· < ·)
    let tks := tks.foldl (fun acc tk => if acc.back? == some tk then acc else acc.push tk) #[]
    return .app "tokens" (tks.map .str)
  | _ => return .app "always"

def behaviorWord : Parser.LeadingIdentBehavior → String
  | .default => "default"
  | .symbol => "symbol"
  | .both => "both"

def main : MetaM Unit := do
  let env ← getEnv
  let byName {α} (a b : Name × α) : Bool :=
    a.1.toString (escape := false) < b.1.toString (escape := false)
  -- Parser declarations.
  let decls := env.constants.fold (init := #[]) fun acc c info =>
    if isParserType info.type then acc.push (c, info) else acc
  let decls := decls.qsort byName
  let owners := decls.foldl (init := {}) fun owners (c, info) =>
    match info.value? with
    | some (.app (.app (.const ``Parser.Parser.mk _) _) (.const f _)) =>
      if owners.contains f then owners else owners.insert f c
    | _ => owners
  let translate (root : Name) (e : Expr) : MetaM SExp :=
    withTransparency .all <| (tr e).run { root, owners }
  let mut parsers := #[]
  for (c, _) in decls do
    parsers := parsers.push (c, ← translate c (mkConst c))
  -- Builtin tokens, categories and members. `@[builtin_*_parser]` leaves a declaration whose
  -- value is `addBuiltin(Leading|Trailing)Parser cat decl parser prio`. The module header is
  -- read with the builtin tokens and its own (`Parser.parseHeader`).
  let mut tokens := (← Parser.builtinTokenTable.get).values ++ (Parser.Module.updateTokens {}).values
  let mut cats := (← Parser.builtinParserCategoriesRef.get).toList.toArray.map fun (cat, c) =>
    (cat, c.behavior)
  let mut members : Array (Name × Bool × Name × Nat) := #[]
  let registrations := env.constants.fold (init := #[]) fun acc _ info =>
    match info.value? with
    | some v =>
      if v.isAppOfArity ``Parser.addBuiltinLeadingParser 4
        || v.isAppOfArity ``Parser.addBuiltinTrailingParser 4 then acc.push v else acc
    | none => acc
  for v in registrations do
    members := members.push (← evalName (v.getArg! 0),
      v.isAppOf ``Parser.addBuiltinLeadingParser, ← evalName (v.getArg! 1), ← evalNat (v.getArg! 3))
  -- The same from the parser extension entries of every module and of this file, scoped ones
  -- included.
  let ext := Parser.parserExtension.ext.toEnvExtension.getState env
  for entries in ext.importedEntries.push ext.state.newEntries.toArray do
    for entry in entries do
      match (match entry with | .global e | .scoped _ e => e) with
      | .token tk => tokens := tokens.push tk
      | .category cat _ behavior => cats := cats.push (cat, behavior)
      | .parser cat decl prio =>
        -- As in `mkParserOfConstant`, the declared type says whether the parser is trailing.
        let type := (← getConstInfo decl).type
        let trailing := type.isConstOf ``Parser.TrailingParser || type.isConstOf ``TrailingParserDescr
        members := members.push (cat, !trailing, decl, prio)
      | .kind _ => pure ()
  -- How Lean indexes each member, read from the parser itself.
  let categories := (Parser.parserExtension.getState env).categories
  let mut indexed : Array (Name × Bool × Name × Nat × SExp) := #[]
  for (cat, leading, decl, prio) in members do
    indexed := indexed.push (cat, leading, decl, prio, ← indexOf categories decl)
  -- A category also parses an antiquotation, which `prattParser` tries before the leading
  -- parsers when the input starts with `$`, inside quotations or not. It has no declaration
  -- and is listed under its kind.
  for cat in cats.foldl (fun acc (cat, _) => if acc.contains cat then acc else acc.push cat) #[] do
    let kind := cat ++ `pseudo ++ `antiquot
    let body ← translate kind (mkApp (mkConst ``Parser.mkCategoryAntiquotParser) (toExpr cat))
    parsers := parsers.push (kind, body)
    indexed := indexed.push (cat, true, kind, eval_prio default, .app "tokens" #[.str "$"])
  parsers := parsers.qsort byName
  let sortDedup (xs : Array String) : Array String :=
    (xs.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
  let tokenLines := (sortDedup tokens).map fun tk => (SExp.app "token" #[.str tk]).render
  let catLines := sortDedup <| cats.map fun (cat, behavior) =>
    (SExp.app "category" #[.ofName cat, .atom (behaviorWord behavior)]).render
  let memberLines := sortDedup <| indexed.map fun (cat, leading, decl, prio, index) =>
    (SExp.app "member" #[.ofName cat, .atom (if leading then "leading" else "trailing"),
      .ofName decl, .atom (toString prio), index]).render
  let parserLines := parsers.map fun (c, body) => (SExp.app "parser" #[.ofName c, body]).render
  let version := (SExp.app "version" #[.str Lean.versionString]).render
  -- The characters of identifiers, as the tokenizer classifies them.
  let charLines := #[
    (SExp.app "chars" (#[.atom "idFirst"] ++ ranges isIdFirst)).render,
    (SExp.app "chars" (#[.atom "idRest"] ++ ranges isIdRest)).render]
  let lines := #[version] ++ charLines ++ tokenLines ++ catLines ++ memberLines ++ parserLines
  IO.FS.writeFile "grammar/lean.grammar" ("\n".intercalate lines.toList ++ "\n")
  -- The names of the tokens and members, one to a line. The frontend reports a grammar in force
  -- as a set of positions in this list, so a name is a line of fields that spaces separate.
  let memberNames := indexed.map fun (cat, _, decl, _, _) =>
    (cat.toString (escape := false), decl.toString (escape := false))
  let named : Array String := tokens ++ memberNames.flatMap fun (cat, decl) => #[cat, decl]
  let unlistable := named.filter fun name => name.isEmpty || name.any Char.isWhitespace
  unless unlistable.isEmpty do
    throwError "names that are empty or have whitespace cannot be listed: {unlistable}"
  let vocabulary := (sortDedup tokens).map (s!"token {·}") ++
    sortDedup (memberNames.map fun (cat, decl) => s!"member {cat} {decl}")
  IO.FS.writeFile "grammar/lean.vocabulary" ("\n".intercalate vocabulary.toList ++ "\n")
  let totals := [("parsers", parserLines.size), ("categories", catLines.size),
    ("members", memberLines.size), ("tokens", tokenLines.size)]
  -- Report.
  let unknowns := parsers.flatMap fun (c, body) => body.subforms.filterMap fun
    | .list #[.atom "unknown", .str what] => some (what, c)
    | _ => none
  IO.println s!"{totals}"
  IO.println s!"unknown forms: {unknowns.size}"
  for what in sortDedup (unknowns.map (·.1)) do
    let users := unknowns.filter (·.1 == what) |>.map (·.2)
    IO.println s!"  {what}: {users.size} (e.g. {users[0]!})"

end Extract

#eval Extract.main
