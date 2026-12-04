import Lean
import Lean.DocString.Formatter

open Lean

namespace CanonicalFrontend

def hexDigit (n : Nat) : Char :=
  "0123456789abcdef".toList[n]!

def encodeText (s : String) : String :=
  if s.isEmpty then "-" else
    String.ofList <| s.toUTF8.data.toList.flatMap fun b =>
      [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

def decodeDigit (b : UInt8) : Except String Nat :=
  if 48 ≤ b.toNat && b.toNat ≤ 57 then .ok (b.toNat - 48)
  else if 97 ≤ b.toNat && b.toNat ≤ 102 then .ok (b.toNat - 87)
  else .error "request is not lowercase hexadecimal"

def decodeText (s : String) : Except String String := do
  if s == "-" then return ""
  let bytes := s.toUTF8
  if bytes.size % 2 != 0 then throw "odd hexadecimal request length"
  let mut result := ByteArray.empty
  for i in [:bytes.size / 2] do
    let hi ← decodeDigit bytes[2 * i]!
    let lo ← decodeDigit bytes[2 * i + 1]!
    result := result.push (UInt8.ofNat (16 * hi + lo))
  match String.fromUTF8? result with
  | some text => return text
  | none => throw "request is not UTF-8"

abbrev Encoder := StateM (Array String)

def emit (s : String) : Encoder Unit :=
  modify (·.push s)

partial def encodeName : Name → Encoder Unit
  | .anonymous => emit "z"
  | .str parent component => do
      emit "s"
      encodeName parent
      emit (encodeText component)
  | .num parent number => do
      emit "u"
      encodeName parent
      emit (toString number)

def encodeSpan : SourceInfo → Encoder Unit
  | .original _ start _ stop => do
      emit "p"
      emit (toString start.byteIdx)
      emit (toString stop.byteIdx)
  | _ => emit "x"

def encodePreresolved : Syntax.Preresolved → Encoder Unit
  | .namespace name => do
      emit "N"
      encodeName name
  | .decl name fields => do
      emit "D"
      encodeName name
      emit (toString fields.length)
      for field in fields do emit (encodeText field)

partial def encodeSyntax : Syntax → Encoder Unit
  | .missing => emit "m"
  | .atom info value => do
      emit "a"
      emit (encodeText value)
      encodeSpan info
  | .ident info raw value preresolved => do
      emit "i"
      emit (encodeText raw.toString)
      encodeName value
      emit (toString preresolved.length)
      for pre in preresolved do encodePreresolved pre
      encodeSpan info
  | .node _ kind children => do
      emit "n"
      encodeName kind
      emit (toString children.size)
      for child in children do encodeSyntax child

def supportedDeclaration (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Command.declaration &&
  [``Parser.Command.definition, ``Parser.Command.abbrev,
    ``Parser.Command.theorem, ``Parser.Command.example, ``Parser.Command.inductive,
    ``Parser.Command.structure, ``Parser.Command.instance, ``Parser.Command.opaque,
    ``Parser.Command.axiom, ``Parser.Command.coinductive,
    ``Parser.Command.classInductive].contains stx[1].getKind

partial def parsedOnlyCommand (bundledOnly : Bool) (stx : Syntax) : Bool :=
  supportedDeclaration stx ||
  [``Parser.Command.variable, ``Parser.Command.deriving,
    ``Parser.Command.universe, ``Parser.Command.moduleDoc,
    ``Parser.Command.export, ``Parser.Command.include, ``Parser.Command.omit,
    ``Parser.Command.grindPattern, ``Parser.Command.addDocString,
    ``Parser.Command.classAbbrev, `Lean.Parser.commandSeal__, `Lean.Parser.commandUnseal__,
    ``Parser.Command.grindAnnotated, ``Parser.Command.initGrindNorm,
    ``Parser.Command.init_quot, `Lean.Parser.Tactic.normCastAddElim,
    `Lean.«command__Unif_hint____Where_|_-⊢__»,
    ``Parser.Command.recommended_spelling, ``Parser.Command.docs_to_verso,
    `Lake.configDecl, `Lake.nonemptyTypeCmd, `Lake.hydrateOpaqueTypeCmd,
    `Lake.builtinFacetCommand, `Lake.dataTypeDecl].contains stx.getKind ||
  (stx.isOfKind ``Parser.Command.in &&
    [``Parser.Command.open, ``Parser.Command.include, ``Parser.Command.omit,
      ``Parser.Command.variable, ``Parser.Command.universe].contains stx[0].getKind &&
    parsedOnlyCommand bundledOnly stx[2]) ||
  (bundledOnly &&
    ([``Parser.Command.initialize, ``Parser.Command.eval, `Lean.runCmd,
       ``Parser.Command.attribute, ``Parser.Command.set_option,
       `Lean.Option.registerBuiltinOption, `Lean.Option.registerOption].contains stx.getKind ||
      (stx.isOfKind ``Parser.Command.in &&
        [``Parser.Command.set_option, ``Parser.Command.attribute].contains stx[0].getKind &&
        parsedOnlyCommand bundledOnly stx[2]))) ||
  (stx.isOfKind ``Parser.Command.mutual && stx[1].getArgs.all supportedDeclaration)

/--
The value a `set_option` gives, as Lean's elaborator reads it (`Elab.elabSetOption`), and as its
parser does for the syntax after `set_option … in` (`Parser.withSetOption`).
-/
def optionValue? (value : Syntax) : Option DataValue :=
  if let some text := value.isStrLit? then some (.ofString text)
  else if let some number := value.isNatLit? then some (.ofNat number)
  else if let .atom _ "true" := value then some (.ofBool true)
  else if let .atom _ "false" := value then some (.ofBool false)
  else none

/--
The options in force after a `set_option` command. Lean hands them to the parser of every later
command of the scope, and some of its parsers look at them: with `doc.verso`, a documentation
comment is read as markup. The command is not elaborated here, so that an option declared by a
module that was left out is not an error.
-/
def setOption (command : Syntax) (opts : Options) : Options :=
  match optionValue? command[3] with
  | some value => opts.insert command[1].getId.eraseMacroScopes value
  | none => opts

def scopeCommand (stx : Syntax) : Bool :=
  [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end,
    ``Parser.Command.open].contains stx.getKind

def syntaxCommand (stx : Syntax) : Bool :=
  [``Parser.Command.mixfix, ``Parser.Command.notation,
    ``Parser.Command.syntax, ``Parser.Command.syntaxAbbrev,
    ``Parser.Command.syntaxCat].contains stx.getKind

/--
Registers only the parser rule(s) for an in-file `mixfix`, `notation`, `syntax`, `syntaxAbbrev`,
or `declare_syntax_cat` command, stripping doc comments and extra attributes and skipping
macro/unexpander elaboration so right-hand sides need not be elaborated.
-/
def registerSyntaxCommand (stx : Syntax) : Elab.Command.CommandElabM Unit := do
  let kind := stx.getKind
  if kind == ``Parser.Command.mixfix || kind == ``Parser.Command.notation then
    let stx ← if kind == ``Parser.Command.mixfix then
      Elab.liftMacroM <| Elab.Command.expandMixfix stx
    else
      pure stx
    match stx with
    | `($[$_doc?:docComment]? $[@[$_attrs?,*]]? $attrKind:attrKind
        notation $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $items* => $_rhs) =>
      let syntaxParts ← Elab.liftMacroM <| items.mapM Elab.Command.expandNotationItemIntoSyntaxItem
      let cat := mkIdentFrom stx `term
      let synCmd ← `($attrKind:attrKind syntax $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $[$syntaxParts]* : $cat)
      discard <| Elab.Command.elabSyntax synCmd
    | _ => throwError "unsupported notation syntax"
  else if kind == ``Parser.Command.syntax then
    match stx with
    | `($[$_doc?:docComment]? $[@[$_attrs?,*]]? $attrKind:attrKind
        syntax $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $[$ps:stx]* : $catStx) =>
      let synCmd ← `($attrKind:attrKind syntax $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $[$ps:stx]* : $catStx)
      discard <| Elab.Command.elabSyntax synCmd
    | _ => throwError "unsupported syntax command"
  else if kind == ``Parser.Command.syntaxAbbrev then
    match stx with
    | `($[$_doc?:docComment]? $[$vis?:visibility]? syntax $declName:ident := $[$ps:stx]*) =>
      let abbrevCmd ← `($[$vis?:visibility]? syntax $declName:ident := $[$ps:stx]*)
      Elab.Command.elabSyntaxAbbrev abbrevCmd
    | _ => throwError "unsupported syntaxAbbrev command"
  else if kind == ``Parser.Command.syntaxCat then
    Elab.Command.elabDeclareSyntaxCat (stx.setArg 0 (mkNullNode #[]))
  else
    throwError "unsupported syntax command"

def diagnostics (messages : MessageLog) : IO String := do
  let texts ← messages.toList.mapM (·.toString)
  return String.intercalate "\n" texts

partial def safeImportName : Name → Bool
  | .anonymous => true
  | .str parent part =>
    !part.isEmpty && part != "." && part != ".." &&
      !part.contains '/' && !part.contains '\\' && !part.contains ':' &&
      !part.contains '\x00' && safeImportName parent
  | .num .. => false

-- These declarations describe syntax only; they do not install macros or tactics.
def installParserSyntax (env : Environment) (opts : Options) (source : String) :
    IO (Except String Environment) := do
  match Parser.runParserCategory env `command source with
  | .error msg => return .error msg
  | .ok stx =>
    let inputCtx := Parser.mkInputContext source "<canolean-parser-syntax>"
    let (_, parserState, _) ← Parser.parseHeader inputCtx
    let frontend : Elab.Frontend.State :=
      { commandState := Elab.Command.mkState env {} opts
        parserState, cmdPos := 0 }
    let (_, updated) ←
      ((Elab.Frontend.elabCommandAtFrontend stx).run { inputCtx }).run frontend
    if updated.commandState.messages.hasErrors then
      return .error (← diagnostics updated.commandState.messages)
    return .ok updated.commandState.env

def bundledShims : List (Name × String) := [
  (`Mathlib.Logic.Equiv.Defs, "syntax:25 (name := canoleanEquiv) term:25 \" ≃ \" term:26 : term"),
  (`Mathlib.Data.Finset.Max, "syntax (name := canoleanTop) \"⊤\" : term"),
  (`Mathlib.Data.Finset.Max,
   "syntax:max (name := canoleanCoeFunction) \"(\" \"↑\" \")\" : term"),
  (`Mathlib.Tactic.CongrExclamation,
   "syntax (name := canoleanCongrBang) \"congr!\" Lean.Parser.Tactic.optConfig (ppSpace num)? : tactic")
]

structure ResolvedHeader where
  isModule : Bool
  imports : Array Import
  shims : Array String

def resolveHeader (bundledDir : Option System.FilePath) (header : Elab.HeaderSyntax) :
    IO ResolvedHeader := do
  let requested := Elab.HeaderSyntax.imports header
  match bundledDir with
  | none => return { isModule := header.isModule, imports := requested, shims := #[] }
  | some dir => do
    let imports ← requested.filterM fun imp =>
      (Lean.modToFilePath dir imp.module "olean").pathExists
    -- Local imports can transitively expose Lean's bundled JSON notation.
    let imports := if imports.size < requested.size &&
        !imports.any (·.module == `Lean.Data.Json.Elab) then
      imports.push { module := `Lean.Data.Json.Elab }
    else imports
    let shims := bundledShims.foldl (init := #[]) fun acc (mod, decl) =>
      if requested.any (·.module == mod) then acc.push decl else acc
    return { isModule := header.isModule, imports, shims }

def loadHeader (bundledDir : Option System.FilePath)
    (header : Elab.HeaderSyntax) (resolved : ResolvedHeader) (opts : Options)
    (messages : MessageLog) (ctx : Parser.InputContext) :
    IO (Except String Environment) := do
  let (env, messages) ← withImporting do
    unsafe Lean.enableInitializersExecution
    match bundledDir with
    | none => Elab.processHeader header opts messages ctx (mainModule := `CanoleanInput)
    | some _ =>
      Elab.processHeaderCore ⟨0⟩ resolved.imports resolved.isModule opts messages ctx
        (mainModule := `CanoleanInput)
  if messages.hasErrors then return .error (← diagnostics messages)
  let mut env := env
  for syntaxDecl in resolved.shims do
    match ← installParserSyntax env opts syntaxDecl with
    | .error msg => return .error msg
    | .ok updated => env := updated
  return .ok env

def attachLeading (info : SourceInfo) : StateM String.Pos.Raw SourceInfo := do
  match info with
  | .original lead pos trail stop =>
    let prev ← get
    let next := (trail.posOf '\n').offsetBy trail.startPos
    set next
    return .original { lead with startPos := prev } pos { trail with stopPos := next } stop
  | _ => return info

partial def updateLeading (stx : Syntax) : StateM String.Pos.Raw Syntax := do
  match stx with
  | .atom info value => return .atom (← attachLeading info) value
  | .ident info raw name pre => return .ident (← attachLeading info) raw name pre
  | .node info kind args =>
    if kind == choiceKind then
      -- Alternatives cover the same input; each starts at the same trivia position.
      let start ← get
      let mut stop := start
      let mut updated := #[]
      for i in [:args.size] do
        set start
        updated := updated.push (← updateLeading args[i]!)
        if i == 0 then stop ← get
      set stop
      return .node info kind updated
    else
      return .node info kind (← args.mapM updateLeading)
  | .missing => return .missing

/--
The names a grammar in force is reported with: every token and every member of a syntax category
of the toolchain's bundled libraries, in the order of `grammar/lean.vocabulary`, which
`grammar/Extract.lean` writes. A grammar is reported as the positions of its names in the two
lists, and the formatter has the same lists to read them with.
-/
structure Vocabulary where
  /-- The position of each token. -/
  tokens : Std.HashMap String Nat
  /-- The position of each member, by category. -/
  members : Std.HashMap String (Std.HashMap String Nat)
  tokenCount : Nat
  memberCount : Nat
  /-- Identifies the lists: the formatter checks that it was built with the same ones. -/
  digest : UInt64
  deriving Inhabited

/-- FNV-1a, as `Vocabulary::parse` computes it in `src/grammar.rs`. -/
def digestOf (text : String) : UInt64 :=
  text.toUTF8.foldl (fun hash byte => (hash ^^^ byte.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- `grammar/lean.vocabulary` as it is when this file is compiled. -/
def vocabularyText : String := include_str "../grammar/lean.vocabulary"

/-- The vocabulary that `text` lists: a token or a member to a line, counted in the order read. -/
def Vocabulary.parse (text : String) : Except String Vocabulary := do
  let mut tokens : Std.HashMap String Nat := {}
  let mut members : Std.HashMap String (Std.HashMap String Nat) := {}
  let mut tokenCount := 0
  let mut memberCount := 0
  -- A checkout may have turned the line ends into CRLF.
  for line in (text.replace "\r" "").splitOn "\n" do
    match line.splitOn " " with
    | ["token", token] =>
      tokens := tokens.insert token tokenCount
      tokenCount := tokenCount + 1
    | ["member", category, member] =>
      members := members.alter category fun known => some ((known.getD {}).insert member memberCount)
      memberCount := memberCount + 1
    | [""] => pure ()
    | _ => throw s!"malformed line in grammar/lean.vocabulary: {line}"
  return { tokens, members, tokenCount, memberCount, digest := digestOf text }

/-- The vocabulary this frontend was built with, read once as it starts. -/
initialize vocabulary : Vocabulary ← IO.ofExcept (Vocabulary.parse vocabularyText)

/-- A set of positions below `count`, with none in it yet: a bit for each, eight to a byte. -/
def noPositions (count : Nat) : ByteArray :=
  ⟨Array.replicate ((count + 7) / 8) 0⟩

def addPosition (positions : ByteArray) (index : Nat) : ByteArray :=
  positions.set! (index / 8) (positions.get! (index / 8) ||| (1 : UInt8) <<< (index % 8).toUInt8)

def encodeBytes (bytes : ByteArray) : String :=
  if bytes.isEmpty then "-" else
    bytes.foldl (init := "") fun text b =>
      (text.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))

/--
A grammar in force: the tokens of the token table and the members of each syntax category.
Scoped syntax comes and goes with the namespaces a file opens, so the grammar can differ from
one command to the next, and inside a command after `open … in`.

The names are given by their positions in the vocabulary. A name that the vocabulary lacks is
syntax that the grammar data does not describe, and is given in full.
-/
structure Available where
  tokens : ByteArray
  otherTokens : Array String
  members : ByteArray
  otherMembers : Array (String × String)
  otherMemberNames : Array (Name × Name) := #[]
  deriving BEq

def available (tokens : Parser.TokenTable) (categories : Parser.ParserCategories)
    (localParsers : Std.HashSet (Name × Name) := {}) : Available :=
  let (found, otherTokens) := tokens.values.foldl
    (init := (noPositions vocabulary.tokenCount, #[])) fun (found, others) token =>
      match vocabulary.tokens[token]? with
      | some index => (addPosition found index, others)
      | none => (found, others.push token)
  let (members, otherMembers, otherMemberNames) := categories.foldl
    (init := (noPositions vocabulary.memberCount, #[], #[])) fun acc catName info =>
      let category := catName.toString (escape := false)
      let known := vocabulary.members.getD category {}
      info.kinds.foldl (init := acc) fun (found, others, otherNames) memberName _ =>
        let member := memberName.toString (escape := false)
        if localParsers.contains (catName, memberName) then
          (found, others.push (category, member), otherNames.push (catName, memberName))
        else match known[member]? with
        | some index => (addPosition found index, others, otherNames)
        | none => (found, others.push (category, member), otherNames.push (catName, memberName))
  { tokens := found, otherTokens := otherTokens.qsort (· < ·), members
    otherMembers := otherMembers.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
    otherMemberNames }

namespace OnDemandExtract

open Lean Meta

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

end SExp

inductive Arg where
  | parser (i : Nat)
  | name (i : Nat)
  | nat (i : Nat)
  | str (i : Nat)
  | sym (i : Nat)
  | bool (i : Nat)
  | lit (x : SExp)

def Arg.atom (s : String) : Arg := .lit (.atom s)

def Arg.index? : Arg → Option Nat
  | parser i | name i | nat i | str i | sym i | bool i => some i
  | lit _ => none

def raw : SExp := .app "raw"

open Arg in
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
  (``Parser.withOpen, "scope", #[atom "open", parser 0]),
  (``Parser.withOpenDecl, "scope", #[atom "open", parser 0]),
  (``Parser.withoutForbidden, "unforbid", #[parser 0]),
  (``Parser.recover, "recover", #[parser 0]),
  (``Parser.recover', "recover", #[parser 0]),
  (``Parser.checkStackTop, "check", #[]),
  (``Parser.checkPrec, "checkPrec", #[nat 0]),
  (``Parser.checkLhsPrec, "checkLhsPrec", #[nat 0]),
  (``Parser.setLhsPrec, "setLhsPrec", #[nat 0]),
  (``Parser.pushNone, "pushNone", #[]),
  (``Parser.eoi, "eoi", #[]),
  (``Parser.error, "error", #[str 0]),
  (``Parser.errorAtSavedPos, "error", #[str 0]),
  (``Parser.checkWsBefore, "guard", #[atom "ws"]),
  (``Parser.checkNoWsBefore, "guard", #[atom "noWs"]),
  (``Parser.checkLinebreakBefore, "guard", #[atom "linebreak"]),
  (``Parser.checkColGt, "guard", #[atom "colGt"]),
  (``Parser.checkColGe, "guard", #[atom "colGe"]),
  (``Parser.checkColEq, "guard", #[atom "colEq"]),
  (``Parser.checkLineEq, "guard", #[atom "lineEq"]),
  (``Parser.checkNoImmediateColon, "notFollowedBy",
    #[lit (.app "seq" #[.app "guard" #[.atom "noWs"], .app "rawCh" #[.str ":"]])]),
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
  (``Parser.Command.commentBodyFn, "seq", #[lit raw, lit raw]),
  (`Lean.Html.Syntax.parseFirstMany, "node", #[name 0, lit raw]),
  (``Parser.nodeFn, "node", #[name 0, parser 1]),
  (``Parser.interpolatedStrFn, "interpolatedStr", #[parser 0]),
  (`Lean.Doc.Parser.matchingDelimiterLengths, "seq", #[parser 0, parser 2, parser 0]),
  (``Doc.Parser.ifVerso, "alt", #[parser 0, parser 1]),
  (``Doc.Parser.ifVersoModuleDocs, "alt", #[parser 0, parser 1]),
  (``ParserDescr.node, "lead", #[name 0, nat 1, parser 2]),
  (``ParserDescr.trailingNode, "trail", #[name 0, nat 1, nat 2, parser 3]),
  (``ParserDescr.nodeWithAntiquot, "node", #[name 1, parser 2]),
  (``ParserDescr.sepBy, "sepBy", #[parser 0, sym 1, parser 2, bool 3]),
  (``ParserDescr.sepBy1, "sepBy1", #[parser 0, sym 1, parser 2, bool 3]),
  (``ParserDescr.symbol, "sym", #[sym 0]),
  (``ParserDescr.nonReservedSymbol, "nonReserved", #[sym 0]),
  (``ParserDescr.unicodeSymbol, "unicode", #[sym 0, sym 1]),
  (``ParserDescr.cat, "cat", #[name 0, nat 1]),
  (``Parser.skip, "eps", #[]),
  (``Parser.ppHardSpace, "eps", #[]),
  (``Parser.ppSpace, "eps", #[]),
  (``Parser.ppLine, "eps", #[]),
  (``Parser.ppAllowUngrouped, "eps", #[]),
  (``Parser.ppHardLineUnlessUngrouped, "eps", #[])]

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

def builders : List Name := [``Parser.withFn, ``Parser.adaptCacheableContext]

def isParserType (type : Expr) : Bool :=
  [``Parser.Parser, ``Parser.TrailingParser, ``ParserDescr, ``TrailingParserDescr].any type.isConstOf

unsafe def evalImpl (α : Type) [ReduceEval α] (type : Expr) (e : Expr) : MetaM α := do
  try reduceEval e catch _ => evalExpr α type e

def evalName (e : Expr) : MetaM Name := unsafe evalImpl Name (mkConst ``Name) e
def evalNat (e : Expr) : MetaM Nat := unsafe evalImpl Nat (mkConst ``Nat) e
def evalStr (e : Expr) : MetaM String := unsafe evalImpl String (mkConst ``String) e
def evalBool (e : Expr) : MetaM Bool := unsafe evalImpl Bool (mkConst ``Bool) e
def evalChar (e : Expr) : MetaM Char := unsafe evalExpr Char (mkConst ``Char) e
def evalStrs (e : Expr) : MetaM (Array String) :=
  unsafe evalExpr (Array String) (mkApp (mkConst ``Array [.zero]) (mkConst ``String)) e

partial def applyDefaults (e : Expr) : MetaM Expr := do
  match ← inferType e with
  | .forallE _ d _ _ => if d.isOptParam then applyDefaults (mkApp e d.appArg!) else return e
  | _ => return e

structure Context where
  root : Name
  owners : Std.HashMap Name Name
  args : Std.HashMap FVarId SExp := {}
  refs : IO.Ref (Array Name)

abbrev M := ReaderT Context MetaM

def translateAlias (alias : Name) (declName : Name) (args : Array SExp) : SExp :=
  let semiSep : SExp := .app "alt" #[
    .app "sym" #[.str ";"],
    .app "seq" #[.app "guard" #[.atom "colEq"], .app "guard" #[.atom "linebreak"], .app "pushNone"]
  ]
  match alias, args.toList with
  | `andthen, [a, b] => SExp.mk "seq" #[a, b]
  | `orelse, [a, b] => SExp.mk "alt" #[a, b]
  | `optional, [a] => .app "opt" #[a]
  | `many, [a] => .app "many" #[a]
  | `many1, [a] => .app "many1" #[a]
  | `manyIndent, [a] =>
    .app "scope" #[.atom "position", .app "many" #[.app "seq" #[.app "guard" #[.atom "colGe"], a]]]
  | `many1Indent, [a] =>
    .app "scope" #[.atom "position", .app "many1" #[.app "seq" #[.app "guard" #[.atom "colGe"], a]]]
  | `sepByIndentSemicolon, [a] =>
    .app "scope" #[.atom "position",
      .app "sepBy" #[.app "seq" #[.app "guard" #[.atom "colGe"], a], .str ";", semiSep, .atom "true"]]
  | `sepBy1IndentSemicolon, [a] =>
    .app "scope" #[.atom "position",
      .app "sepBy1" #[.app "seq" #[.app "guard" #[.atom "colGe"], a], .str ";", semiSep, .atom "true"]]
  | `atomic, [a] => .app "atomic" #[a]
  | `lookahead, [a] => .app "lookahead" #[a]
  | `notFollowedBy, [a] => .app "notFollowedBy" #[a]
  | `withPosition, [a] => .app "scope" #[.atom "position", a]
  | `withoutPosition, [a] => .app "scope" #[.atom "noPosition", a]
  | `withoutForbidden, [a] => .app "unforbid" #[a]
  | `recover, [a] => .app "recover" #[a]
  | `group, [a] => .app "node" #[.str "group", a]
  | `patternIgnore, [a] => .app "node" #[.str "patternIgnore", a]
  | `interpolatedStr, [a] => .app "interpolatedStr" #[a]
  | `ppGroup, [a] | `ppIndent, [a] | `ppDedent, [a] | `ppDedentIfGrouped, [a]
  | `ppRealFill, [a] | `ppRealGroup, [a] | `withoutVersoSyntax, [a] => a
  | _, [] =>
    match rules.lookup (privateToUserName declName) with
    | some (head, spec) =>
      if spec.all (·.index?.isNone) then
        .mk head (spec.map fun
          | .lit x => x
          | _ => SExp.unknown (declName.toString (escape := false)))
      else
        .app "ref" #[.ofName declName]
    | none => .app "ref" #[.ofName declName]
  | _, _ => SExp.unknown s!"alias {alias}"

partial def tr (e : Expr) (blame : Option String := none) (depth : Nat := 0) : M SExp := do
  let next (e : Expr) (blame := blame) : M SExp := tr e blame (depth + 1)
  let ctx ← read
  let unknown (_ : Unit) := SExp.unknown (blame.getD (ctx.root.toString (escape := false)))
  if let .proj ``Parser.Parser 1 p := e.consumeMData then return ← next p none
  let e ← whnfCore e
  if let .fvar x := e then
    if let some s := ctx.args[x]? then return s
  if e.isLambda then
    let e ← lambdaTelescope e fun xs b => do mkLambdaFVars xs (← whnfCore b)
    if e matches .lam _ _ (.lam _ _ (.bvar 0) _) _ then return .app "eps"
    return ← if e.eta.isLambda then pure (unknown ()) else next e.eta
  let .const c us := e.getAppFn | return unknown ()
  let a := e.getAppArgs
  let text := c.toString (escape := false)
  if depth > 256 then return .unknown s!"depth limit at {text}"
  let env ← getEnv
  let cInfo? := env.find? c
  let isParser := match cInfo? with
    | some info => isParserType info.type.getForallBody
    | none => true
  let sub (e : Expr) : M SExp := next e (if isParser then none else blame)
  match c, a.size with
  | ``Parser.Parser.mk, 2 =>
    return ← next a[1]! (blame <|> a[1]!.getAppFn.constName?.map (·.toString (escape := false)))
  | ``Parser.Parser.fn, 1 => return ← next a[0]! none
  | ``ParserDescr.parser, 1 =>
    let declName ← evalName a[0]!
    if env.contains declName then
      return ← next (← applyDefaults (mkConst declName)) none
    return .app "ref" #[.ofName declName]
  | ``ParserDescr.const, 1 | ``ParserDescr.unary, 2 | ``ParserDescr.binary, 3 =>
    let alias ← evalName a[0]!
    let some info := (← Parser.parserAliases2infoRef.get).find? alias
      | return .unknown s!"alias {alias}"
    let args ← (a.extract 1 a.size).mapM sub
    if !env.contains info.declName then
      return translateAlias alias info.declName args
    let type := mkConst ``Parser.Parser
    return ← withLocalDeclsD (args.map fun _ => (`p, fun _ => pure type)) fun xs =>
      withReader (fun ctx => { ctx with
          args := (xs.zip args).foldl (fun m (x, s) => m.insert x.fvarId! s) ctx.args }) do
        next (← applyDefaults (mkAppN (mkConst info.declName) xs)) none
  | ``Parser.withForbiddens, 3 =>
    return .app "forbid" #[.str (" ".intercalate (← evalStrs a[0]!).toList), ← sub a[1]!]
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
  let some info := cInfo? | return .app "ref" #[.ofName c]
  let type := info.type
  let base := (Compiler.isUnsafeRecName? c).getD c
  if a.isEmpty && base != ctx.root then
    if isParserType type then
      ctx.refs.modify (·.push c)
      return .app "ref" #[.ofName c]
    if let some owner := ctx.owners[base]? then
      if owner != ctx.root then
        ctx.refs.modify (·.push owner)
        return .app "ref" #[.ofName owner]
  let impl := Compiler.mkUnsafeRecName base
  let e := if env.contains impl then mkAppN (.const impl us) a else e
  let some e ← unfoldDefinition? e | return .unknown text
  next e (if isParser && !builders.contains c then some text else blame)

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

structure ExtraCache where
  initialized : Bool := false
  owners : Std.HashMap Name Name := {}
  catBehavior : Std.HashMap Name Parser.LeadingIdentBehavior := {}
  memberPrio : Std.HashMap (Name × Name) Nat := {}
  bundledMod : Std.HashMap Nat Bool := {}
  categories : Std.HashMap Name (Array String) := {}
  members : Std.HashMap (Name × Name) String := {}
  parsers : Std.HashMap Name String := {}

def isBundledDecl (bundledDir : System.FilePath) (env : Environment)
    (modCache : Std.HashMap Nat Bool) (decl : Name) : IO (Bool × Std.HashMap Nat Bool) := do
  match env.getModuleIdxFor? decl with
  | none => return (false, modCache)
  | some idx =>
    let i := idx.toNat
    if let some known := modCache[i]? then
      return (known, modCache)
    let isBundled ←
      if h : i < env.header.moduleNames.size then
        (Lean.modToFilePath bundledDir env.header.moduleNames[i] "olean").pathExists
      else pure false
    return (isBundled, modCache.insert i isBundled)

def initCache (env : Environment) (cache : ExtraCache) : ExtraCache :=
  if cache.initialized then cache else
    let owners := env.constants.fold (init := {}) fun owners c info =>
      if isParserType info.type then
        match info.value? with
        | some (.app (.app (.const ``Parser.Parser.mk _) _) (.const f _)) =>
          if owners.contains f then owners else owners.insert f c
        | _ => owners
      else owners
    let ext := Parser.parserExtension.ext.toEnvExtension.getState env
    let (catBehavior, memberPrio) :=
      (ext.importedEntries.push ext.state.newEntries.toArray).foldl (init := ({}, {}))
        fun acc entries =>
          entries.foldl (init := acc) fun (cats, prios) entry =>
            match (match entry with | .global e | .scoped _ e => e) with
            | .category cat _ behavior => (cats.insert cat behavior, prios)
            | .parser cat decl prio => (cats, prios.insert (cat, decl) prio)
            | _ => (cats, prios)
    { cache with initialized := true, owners, catBehavior, memberPrio }

def withLocalEntries (env : Environment) (cache : ExtraCache) : ExtraCache :=
  let ext := Parser.parserExtension.ext.toEnvExtension.getState env
  let (catBehavior, memberPrio) :=
    ext.state.newEntries.foldl (init := (cache.catBehavior, cache.memberPrio)) fun (cats, prios) entry =>
      match (match entry with | .global e | .scoped _ e => e) with
      | .category cat _ behavior => (cats.insert cat behavior, prios)
      | .parser cat decl prio => (cats, prios.insert (cat, decl) prio)
      | _ => (cats, prios)
  { cache with catBehavior, memberPrio }

/--
Extracts grammar skeletons on demand for non-bundled tokens, categories, and parser members
active in `grammars`, reusing cached translations for the current environment.
-/
def extractExtra (bundledDir : System.FilePath) (env : Environment)
    (grammars : Array Available) (cache : ExtraCache) (hasLocal : Bool := false) :
    IO (Except String (String × ExtraCache)) := do
  let hasExtra := grammars.any fun g => !g.otherTokens.isEmpty || !g.otherMemberNames.isEmpty
  if !hasExtra then
    return .ok ("", cache)
  let mut cache := initCache env cache
  if hasLocal then
    cache := withLocalEntries env cache
  let mut tokenSet : Std.HashSet String := {}
  let mut memberSet : Array (Name × Name) := #[]
  let mut seenMember : Std.HashSet (Name × Name) := {}
  for g in grammars do
    for tk in g.otherTokens do
      tokenSet := tokenSet.insert tk
    for pair in g.otherMemberNames do
      unless seenMember.contains pair do
        seenMember := seenMember.insert pair
        memberSet := memberSet.push pair
  let categories := (Parser.parserExtension.getState env).categories
  let coreCtx : Core.Context := {
    fileName := "<canolean-extract>"
    fileMap := FileMap.ofString ""
    maxHeartbeats := 0
  }
  let action : MetaM (ExtraCache × Array String) := do
    let mut cache := cache
    let mut queue : Array Name := #[]
    let mut catLines : Array String := #[]
    let mut memberLines : Array String := #[]
    let mut seenCat : Std.HashSet Name := {}
    let translate (root : Name) (e : Expr) (owners : Std.HashMap Name Name) :
        MetaM (SExp × Array Name) := do
      let refs ← IO.mkRef #[]
      let body ← withTransparency .all <| (tr e).run { root, owners, refs }
      return (body, ← refs.get)
    for (catName, declName) in memberSet do
      let catStr := catName.toString (escape := false)
      if !vocabulary.members.contains catStr && !seenCat.contains catName then
        seenCat := seenCat.insert catName
        let lines ← match cache.categories[catName]? with
          | some existing => pure existing
          | none =>
            let behavior := match cache.catBehavior[catName]? with
              | some b => b
              | none => match categories.find? catName with
                | some info => info.behavior
                | none => .default
            let antiquotKind := catName ++ `pseudo ++ `antiquot
            let (body, refs) ← translate antiquotKind
              (mkApp (mkConst ``Parser.mkCategoryAntiquotParser) (toExpr catName)) cache.owners
            for r in refs do queue := queue.push r
            let lines := #[
              (SExp.app "category" #[.ofName catName, .atom (behaviorWord behavior)]).render,
              (SExp.app "member" #[.ofName catName, .atom "leading", .ofName antiquotKind,
                .atom (toString (eval_prio default)), .app "tokens" #[.str "$"]]).render,
              (SExp.app "parser" #[.ofName antiquotKind, body]).render
            ]
            cache := { cache with categories := cache.categories.insert catName lines }
            pure lines
        catLines := catLines ++ lines
      let antiquotKind := catName ++ `pseudo ++ `antiquot
      if declName == antiquotKind then
        continue
      match cache.members[(catName, declName)]? with
      | some line => memberLines := memberLines.push line
      | none =>
        if env.contains declName then
          let prio := cache.memberPrio.getD (catName, declName) (eval_prio default)
          let type := (← getConstInfo declName).type
          let trailing :=
            type.isConstOf ``Parser.TrailingParser || type.isConstOf ``TrailingParserDescr
          let index ← indexOf categories declName
          let line := (SExp.app "member" #[.ofName catName,
            .atom (if trailing then "trailing" else "leading"),
            .ofName declName, .atom (toString prio), index]).render
          cache := { cache with members := cache.members.insert (catName, declName) line }
          memberLines := memberLines.push line
          queue := queue.push declName
    -- Translate requested members and any transitive non-bundled parser references.
    let mut head := 0
    while h : head < queue.size do
      let declName := queue[head]
      head := head + 1
      if cache.parsers.contains declName then continue
      if !env.contains declName then continue
      let (body, refs) ← translate declName (mkConst declName) cache.owners
      let line := (SExp.app "parser" #[.ofName declName, body]).render
      cache := { cache with parsers := cache.parsers.insert declName line }
      for r in refs do
        if !cache.parsers.contains r && env.contains r then
          let (bundled, updatedMod) ← isBundledDecl bundledDir env cache.bundledMod r
          cache := { cache with bundledMod := updatedMod }
          unless bundled do
            queue := queue.push r
    let tokenLines := (tokenSet.toArray.qsort (· < ·)).map fun tk =>
      (SExp.app "token" #[.str tk]).render
    let parserLines := (cache.parsers.toArray.qsort fun a b =>
      a.1.toString (escape := false) < b.1.toString (escape := false)).map (·.2)
    let lines := tokenLines ++ catLines ++ memberLines ++ parserLines
    return (cache, lines)
  match ← ((action.run' {}).toIO' coreCtx { env }).toBaseIO with
  | .ok (updatedCache, lines) =>
    let text := if lines.isEmpty then "" else "\n".intercalate lines.toList ++ "\n"
    return .ok (text, updatedCache)
  | .error e =>
    return .error (toString e)

end OnDemandExtract

/-- The grammar Lean reads a module header with (`Parser.parseHeader`), whatever it imports. -/
def headerGrammar : IO Available := do
  let state := Parser.parserExtension.getState (← mkEmptyEnvironment)
  return available (Parser.Module.updateTokens state.tokens) state.categories

def encodeAvailable (grammar : Available) : Encoder Unit := do
  emit (encodeBytes grammar.tokens)
  emit (toString grammar.otherTokens.size)
  for token in grammar.otherTokens do emit (encodeText token)
  emit (encodeBytes grammar.members)
  emit (toString grammar.otherMembers.size)
  for (category, member) in grammar.otherMembers do
    emit (encodeText category)
    emit (encodeText member)

/-- The syntax after an `open … in`: its first byte, the end of its last token, its grammar. -/
abbrev Zone := Nat × Nat × Nat

structure Scan where
  grammars : Array Available
  zones : Array Zone
  /--
  The parser states whose grammar has been worked out, each with the index of its grammar. A state
  kept here stays in memory, so that no other can come to have its address.
  -/
  states : Array (Parser.ParserExtension.State × Nat) := #[]
  /-- Parser members registered by in-file `mixfix`/`notation` commands in this module. -/
  localParsers : Std.HashSet (Name × Name) := {}

abbrev ScanM := StateT Scan (Except String)

/-- The index of a grammar among those seen, which it joins if it is new. -/
def intern (grammar : Available) : ScanM Nat := do
  let grammars := (← get).grammars
  match grammars.findIdx? (· == grammar) with
  | some index => return index
  | none =>
    modify fun scan => { scan with grammars := grammars.push grammar }
    return grammars.size

unsafe def sameObjectUnsafe {α : Type} (a b : α) : Bool :=
  ptrEq a b

/--
Whether the two are one object in memory, in compiled code. Only a `true` is acted on, and then
the two are equal.
-/
@[implemented_by sameObjectUnsafe]
def sameObject {α : Type} (_a _b : α) : Bool :=
  false

/--
The index of the grammar in force in `env`. Most scope commands leave Lean's parser state as it
was: entering a namespace that has no scoped syntax, a section, or the end of either. The state
is then the object it was, and its grammar is not worked out again.
-/
def grammarOf (env : Environment) : ScanM Nat := do
  let state := Parser.parserExtension.getState env
  let scan ← get
  if let some (_, index) := scan.states.find? (sameObject ·.1 state) then
    return index
  let index ← intern (available state.tokens state.categories scan.localParsers)
  modify fun scan => { scan with states := scan.states.push (state, index) }
  return index

/--
The context of the syntax after `open … in`, computed as `Parser.withNamespaces` does: the scoped
syntax of each namespace the declaration names is in force there. The flag says whether it names
a namespace at all.
-/
def opened (decl : Syntax) (env : Environment) (currNamespace : Name) (openDecls : List OpenDecl) :
    Environment × List OpenDecl × Bool :=
  let activate (ids : Array Syntax) (simple : Bool) :=
    ids.foldl (init := (env, openDecls, false)) fun (env, openDecls, found) id =>
      (ResolveName.resolveNamespace env currNamespace openDecls id.getId).foldl
        (init := (env, openDecls, found)) fun (env, openDecls, _) ns =>
          (Parser.parserExtension.activateScoped env ns,
            if simple then OpenDecl.simple ns [] :: openDecls else openDecls, true)
  if decl.isOfKind ``Parser.Command.openSimple then activate decl[0].getArgs true
  else if decl.isOfKind ``Parser.Command.openScoped then activate decl[1].getArgs false
  else (env, openDecls, false)

/--
Records the grammar of the syntax after every `open … in` of a command. These are the nodes of
the three parsers that use `withOpen` or `withOpenDecl`: the layout checker expects one entry for
each, and refuses the module otherwise.
-/
partial def scan (currNamespace : Name) (stx : Syntax) (env : Environment)
    (openDecls : List OpenDecl) (grammar : Nat) : ScanM Unit := do
  let .node _ kind args := stx | return
  -- The `open` declaration, if there is one, and the first child read in its context.
  let site : Option (Option Syntax × Nat) :=
    if kind == ``Parser.Term.open || kind == ``Parser.Tactic.open then some (some stx[1], 2)
    else if kind == ``Parser.Command.in then
      some (if stx[0].isOfKind ``Parser.Command.open then some stx[0][1] else none, 1)
    else none
  let some (decl?, first) := site
    | for arg in args do scan currNamespace arg env openDecls grammar
  for arg in args.extract 0 first do scan currNamespace arg env openDecls grammar
  let (env, openDecls, named) := match decl? with
    | some decl => opened decl env currNamespace openDecls
    | none => (env, openDecls, false)
  let grammar ← if named then grammarOf env else pure grammar
  let body := args.extract first args.size
  let (some start, some stop) := ((mkNullNode body).getPos?, (mkNullNode body).getTailPos?)
    | throw "`open … in` is followed by syntax without a source position"
  let zone : Zone := (start.byteIdx, stop.byteIdx, grammar)
  match (← get).zones.find? (·.1 == zone.1) with
  | some known =>
    -- Alternatives of a choice node cover the same input.
    unless known == zone do throw "readings of one `open … in` disagree on its grammar"
  | none => modify fun scan => { scan with zones := scan.zones.push zone }
  for arg in body do scan currNamespace arg env openDecls grammar

/-- A parsed module, the grammars it was parsed with, and where each was in force. -/
structure Parsed where
  tree : Syntax
  grammars : Array Available
  /-- The grammar of the header. -/
  header : Nat
  /-- The grammar each command starts with. -/
  uses : Array Nat
  zones : Array Zone
  /-- On-demand extracted grammar data for non-bundled parsers in force. -/
  extraGrammar : String

abbrev EnvCache := IO.Ref (Option (String × Environment × OnDemandExtract.ExtraCache))

-- Admission precedes the next parse: no grammar-changing command is skipped.
def parseModule (bundledLibDir : System.FilePath) (bundledOnly : Bool) (headerGrammar : Available)
    (cache : EnvCache) (input : String) :
    IO (Except (String × String) Parsed) := do
  let bundledDir := if bundledOnly then some bundledLibDir else none
  let input := input.crlfToLf
  let ctx := Parser.mkInputContext input "<formatter>" (normalizeLineEndings := false)
  let (header, initialState, headerMessages) ← Parser.parseHeader ctx
  if headerMessages.hasErrors then
    return .error ("parse", ← diagnostics headerMessages)
  unless (Elab.HeaderSyntax.imports header).all (fun imp => safeImportName imp.module) do
    return .error ("unsupported", "invalid module path in import")
  let opts := Elab.async.set {} false
  let resolved ← resolveHeader bundledDir header
  let key := s!"{resolved.isModule}:{repr resolved.imports}:{repr resolved.shims}"
  let cached ← cache.get
  let (result, extraCache) ← match cached with
    | some (previous, env, extraCache) =>
        if key == previous then pure (.ok env, extraCache)
        else pure (← loadHeader bundledDir header resolved opts headerMessages ctx, {})
    | none => pure (← loadHeader bundledDir header resolved opts headerMessages ctx, {})
  if let .error message := result then return .error ("parse", message)
  let some env := result.toOption
    | return .error ("internal", "missing environment after loading module header")
  cache.set (some (key, env, extraCache))
  let mut commandState := Elab.Command.mkState env {} opts
  let mut state := initialState
  let mut commands := #[]
  let mut scanned : Scan := { grammars := #[headerGrammar], zones := #[] }
  let mut uses : Array Nat := #[]
  let mut current := 0
  -- Only a scope or notation command changes the environment, and with it the grammar.
  let mut changed := true
  let mut definedSyntax := false
  repeat
    let scope := commandState.scopes.head!
    if changed then
      match (grammarOf commandState.env).run scanned with
      | .ok (index, updated) =>
        current := index
        scanned := updated
      | .error message => return .error ("internal", message)
      changed := false
    uses := uses.push current
    let (command, nextState, messages) :=
      Parser.parseCommand ctx
        { env := commandState.env, options := scope.opts,
          currNamespace := scope.currNamespace, openDecls := scope.openDecls } state {}
    if messages.hasErrors then
      return .error ("parse", ← diagnostics messages)
    if command.isOfKind ``Parser.Command.eoi then
      -- Lean's EOF sentinel uses empty backing strings; retain the final trivia.
      let endPos := nextState.pos
      let empty : Substring.Raw := { str := input, startPos := endPos, stopPos := endPos }
      let eof := Syntax.atom (.original empty endPos empty endPos) ""
      commands := commands.push (command.setArg 0 eof)
      break
    unless parsedOnlyCommand bundledDir.isSome command || scopeCommand command || syntaxCommand command do
      return .error ("unsupported",
        s!"unsupported command {command.getKind}; grammar-changing and executable commands are not admitted")
    if nextState.pos ≤ state.pos then
      return .error ("internal", "Lean parser did not advance")
    match (scan scope.currNamespace command commandState.env scope.openDecls current).run scanned with
    | .ok (_, updated) => scanned := updated
    | .error message => return .error ("unsupported", message)
    commands := commands.push command
    if command.isOfKind ``Parser.Command.set_option then
      -- The option holds to the end of the scope, as when Lean elaborates the command.
      commandState := { commandState with scopes := match commandState.scopes with
        | scope :: outer => { scope with opts := setOption command scope.opts } :: outer
        | [] => [] }
    if syntaxCommand command then
      let cmdCtx : Elab.Command.Context :=
        { fileName := ctx.fileName, fileMap := ctx.fileMap, snap? := none, cancelTk? := none }
      let prevEntries := (Parser.parserExtension.ext.toEnvExtension.getState commandState.env).state.newEntries.length
      match ← ((registerSyntaxCommand command).run cmdCtx).run commandState |>.toBaseIO with
      | .ok ((), updated) =>
        if updated.messages.hasErrors then
          return .error ("parse", ← diagnostics updated.messages)
        let newEntries := (Parser.parserExtension.ext.toEnvExtension.getState updated.env).state.newEntries
        let added := newEntries.take (newEntries.length - prevEntries)
        let localParsers := added.foldl (init := scanned.localParsers) fun acc entry =>
          match (match entry with | .global e | .scoped _ e => e) with
          | .parser cat decl _ => acc.insert (cat, decl)
          | _ => acc
        commandState := updated
        scanned := { scanned with localParsers }
        definedSyntax := true
        changed := true
      | .error e =>
        return .error ("parse", ← e.toMessageData.toString)
    if scopeCommand command then
      let effectiveCommand := if bundledDir.isSome && command.isOfKind ``Parser.Command.open then
        let decl := command[1]
        let known := fun stx : Syntax =>
          !(Lean.ResolveName.resolveNamespace commandState.env scope.currNamespace scope.openDecls stx.getId).isEmpty
        if decl.isOfKind ``Parser.Command.openSimple then
          let (_, names) := decl[0].getArgs.foldl (init := (scope.openDecls, #[])) fun (openDecls, acc) stx =>
            let resolved := Lean.ResolveName.resolveNamespace commandState.env scope.currNamespace openDecls stx.getId
            if resolved.isEmpty then (openDecls, acc)
            else
              let openDecls := resolved.foldl (init := openDecls) fun ds ns => OpenDecl.simple ns [] :: ds
              (openDecls, acc.push stx)
          if names.isEmpty then none
          else some (command.setArg 1 (decl.setArg 0 (mkNullNode names)))
        else if [``Parser.Command.openOnly, ``Parser.Command.openHiding,
            ``Parser.Command.openRenaming].contains decl.getKind && !known decl[0] then
          none
        else if decl.isOfKind ``Parser.Command.openOnly || decl.isOfKind ``Parser.Command.openHiding then
          let namespaces := Lean.ResolveName.resolveNamespace commandState.env scope.currNamespace
            scope.openDecls decl[0].getId
          let names := decl[2].getArgs.filter fun stx =>
            namespaces.any fun ns => commandState.env.contains (ns ++ stx.getId)
          if names.isEmpty && decl.isOfKind ``Parser.Command.openOnly then none
          else if names.isEmpty then
            some (command.setArg 1 (.node .none ``Parser.Command.openSimple #[mkNullNode #[decl[0]]]))
          else some (command.setArg 1 (decl.setArg 2 (mkNullNode names)))
        else some command
      else some command
      if let some command := effectiveCommand then
        let frontend : Elab.Frontend.State :=
          { commandState, parserState := state, cmdPos := state.pos }
        let (_, updated) ←
          ((Elab.Frontend.elabCommandAtFrontend command).run { inputCtx := ctx }).run frontend
        if updated.commandState.messages.hasErrors then
          return .error ("parse", ← diagnostics updated.commandState.messages)
        commandState := updated.commandState
        changed := true
    state := nextState
  let stx := (updateLeading (.node .none ``Parser.Module.module #[header.raw, mkNullNode commands])).run' 0
  unless stx.reprint == some input do
    return .error ("unsupported", "Lean syntax does not reprint the exact input")
  let extraGrammar ← if definedSyntax then
    match ← OnDemandExtract.extractExtra bundledLibDir commandState.env scanned.grammars extraCache true with
    | .ok (extra, _) => pure extra
    | .error message => return .error ("unsupported", s!"on-demand grammar extraction failed: {message}")
  else
    match ← OnDemandExtract.extractExtra bundledLibDir env scanned.grammars extraCache false with
    | .ok (extra, updatedExtra) =>
      cache.set (some (key, env, updatedExtra))
      pure extra
    | .error message => return .error ("unsupported", s!"on-demand grammar extraction failed: {message}")
  return .ok {
    tree := stx, grammars := scanned.grammars, header := 0, uses, zones := scanned.zones
    extraGrammar
  }

def parseVersoComment (env : Environment) (opener : String) (text : String) (indent : Nat) :
    Option Syntax :=
  let pad := String.ofList (List.replicate indent ' ')
  let src := pad ++ text ++ "\n" ++ (if opener == "/--" then pad ++ "def x := 1\n" else "")
  let ictx := Parser.mkInputContext src "<verso>" (normalizeLineEndings := false)
  let opts := Options.empty.setBool `doc.verso true |>.setBool `doc.verso.module true
  let (cmd, _, msgs) := Parser.parseCommand ictx { env, options := opts } {} {}
  if msgs.hasErrors then none
  else if opener == "/-!" then
    if cmd.isOfKind ``Parser.Command.moduleDoc && cmd.getNumArgs == 2 &&
        cmd[1].isOfKind ``Parser.Command.versoCommentBody then
      some cmd[1]
    else none
  else
    if cmd.isOfKind ``Parser.Command.declaration then
      let mods := cmd[0]
      if mods[0].getNumArgs == 1 && mods[0][0].isOfKind ``Parser.Command.docComment &&
          mods[0][0].getNumArgs == 2 && mods[0][0][1].isOfKind ``Parser.Command.versoCommentBody then
        some mods[0][0][1]
      else none
    else none

partial def stripSyntaxInfo : Syntax → Syntax
  | .missing => .missing
  | .atom _ v => .atom .none v
  | .ident _ r v p => .ident .none r v p
  | .node _ k args => .node .none k (args.map stripSyntaxInfo)

def versoCandidates (opener : String) (body : Syntax) (indent : Nat) : List String :=
  if !body.isOfKind ``Parser.Command.versoCommentBody || body.getNumArgs < 1 then []
  else
    let markup := body[0]
    if markup.isOfKind Lean.Doc.parseFailureKind then []
    else
      let raw := (Lean.Doc.Parser.versoDocumentToString (⟨markup⟩ : Lean.Doc.VersoDocument)).trimAsciiEnd.copy
      let pad := String.ofList (List.replicate indent ' ')
      let multiline :=
        let lines := (raw.splitOn "\n").map fun l => if l.isEmpty then "" else pad ++ l
        opener ++ "\n" ++ "\n".intercalate lines ++ "\n" ++ pad ++ "-/"
      let multilineNoTrailingNl :=
        let lines := (raw.splitOn "\n").map fun l => if l.isEmpty then "" else pad ++ l
        opener ++ "\n" ++ "\n".intercalate lines ++ " -/"
      if raw.contains '\n' then
        [multiline, multilineNoTrailingNl]
      else if raw.isEmpty then
        [opener ++ " -/", opener ++ "\n" ++ pad ++ "-/"]
      else
        [opener ++ " " ++ raw ++ " -/", opener ++ " " ++ raw ++ "-/", multiline]

def reindentVerbatimVerso (raw : String) (sourceCol targetCol : Nat) : Option String :=
  match raw.splitOn "\n" with
  | [] => none
  | [single] => some single
  | first :: rest =>
    let minIndent := rest.foldl (init := sourceCol) fun acc line =>
      let trimmed := line.dropWhile (· == ' ') |>.copy
      if trimmed.isEmpty then acc else min acc (line.length - trimmed.length)
    let pad := String.ofList (List.replicate targetCol ' ')
    let newRest := rest.map fun line =>
      let trimmed := line.dropWhile (· == ' ') |>.copy
      if trimmed.isEmpty then ""
      else
        let ind := line.length - trimmed.length
        let extra := String.ofList (List.replicate (ind - minIndent) ' ')
        pad ++ extra ++ trimmed
    some ("\n".intercalate (first :: newRest))

def formatVersoComment (env : Environment) (sourceCol targetCol : Nat) (opener raw : String) :
    Except (String × String) String := do
  unless opener == "/--" || opener == "/-!" do
    throw ("unsupported", "verso extension: unexpected documentation delimiter")
  let some origBody := parseVersoComment env opener raw sourceCol
    | throw ("unsupported", "verso extension: could not parse Verso documentation comment")
  if origBody.getNumArgs < 1 || origBody[0].isOfKind Lean.Doc.parseFailureKind then
    throw ("unsupported", "verso extension: Verso documentation comment contains a parse failure")
  let origStripped := stripSyntaxInfo origBody
  let preserves (cand : String) : Bool :=
    match parseVersoComment env opener cand targetCol with
    | some reparsed => stripSyntaxInfo reparsed == origStripped
    | none => false
  if let some reindented := reindentVerbatimVerso raw sourceCol targetCol then
    if preserves reindented then
      return reindented
  if let some formatted := (versoCandidates opener origBody targetCol).find? preserves then
    return formatted
  throw ("unsupported", "verso extension: could not preserve Verso AST at target column")

def getVersoEnv (cache : EnvCache) (fallback : IO.Ref (Option Environment)) : IO Environment := do
  if let some (_, env, _) ← cache.get then
    return env
  if let some env ← fallback.get then
    return env
  let env ← importModules #[{ module := `Init }] {}
  fallback.set (some env)
  return env

def serve (bundledLibDir : System.FilePath) (bundledOnly : Bool) : IO Unit := do
  let cache ← IO.mkRef (none : Option (String × Environment × OnDemandExtract.ExtraCache))
  let versoFallback ← IO.mkRef (none : Option Environment)
  let headerGrammar ← headerGrammar
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let lists := String.ofList <| (List.range 16).map fun digit =>
    hexDigit ((vocabulary.digest >>> (60 - 4 * digit).toUInt64).toNat % 16)
  stdout.putStrLn s!"lean-canonical-frontend-v5 {Lean.versionString} {lists}"
  stdout.flush
  repeat
    let line ← stdin.getLine
    -- At the end of input, leave from here. Returning would first release the environment,
    -- object by object, which takes longer than the rest of the exit.
    if line.isEmpty then IO.Process.exit 0
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "verso " then
      let response ← match trimmed.splitOn " " with
        | ["verso", srcStr, tgtStr, openerHex, rawHex] =>
          match srcStr.toNat?, tgtStr.toNat?, decodeText openerHex, decodeText rawHex with
          | some sourceCol, some targetCol, .ok opener, .ok raw => do
            let env ← getVersoEnv cache versoFallback
            match formatVersoComment env sourceCol targetCol opener raw with
            | .ok formatted => pure ("ok " ++ encodeText formatted)
            | .error (kind, message) => pure s!"{kind} {encodeText message}"
          | _, _, _, _ => pure s!"internal {encodeText "invalid verso format request"}"
        | _ => pure s!"internal {encodeText "malformed verso format request"}"
      stdout.putStrLn response
      stdout.flush
      continue
    let result ← match decodeText trimmed with
      | .error message => pure (.error ("internal", message))
      | .ok input => parseModule bundledLibDir bundledOnly headerGrammar cache input
    let response := match result with
      | .error (kind, message) => s!"{kind} {encodeText message}"
      | .ok parsed =>
          let encode : Encoder Unit := do
            emit (toString parsed.grammars.size)
            for grammar in parsed.grammars do encodeAvailable grammar
            emit (toString parsed.header)
            emit (toString parsed.uses.size)
            for use in parsed.uses do emit (toString use)
            emit (toString parsed.zones.size)
            for (start, stop, grammar) in parsed.zones do
              emit (toString start)
              emit (toString stop)
              emit (toString grammar)
            emit (encodeText parsed.extraGrammar)
            encodeSyntax parsed.tree
          "ok " ++ String.intercalate " " (encode.run #[]).2.toList
    stdout.putStrLn response
    stdout.flush

def parseCliArgs : List String → Bool → List System.FilePath →
    Except String (Bool × List System.FilePath)
  | [], bundledOnly, paths =>
    if bundledOnly && !paths.isEmpty then
      .error "--bundled-only cannot be combined with --search-path"
    else
      .ok (bundledOnly, paths.reverse)
  | "--bundled-only" :: rest, _, paths => parseCliArgs rest true paths
  | "--search-path" :: hex :: rest, bundledOnly, paths => do
    let decoded ← decodeText hex
    parseCliArgs rest bundledOnly (System.FilePath.mk decoded :: paths)
  | _, _, _ => .error "unexpected frontend arguments"

end CanonicalFrontend

def main (args : List String) : IO Unit := do
  unless Lean.versionString == "4.36.0" do
    throw <| IO.userError s!"Lean 4.36.0 required, found {Lean.versionString}"
  let (bundledOnly, extraPaths) ← IO.ofExcept (CanonicalFrontend.parseCliArgs args false [])
  let dir ← Lean.getLibDir (← Lean.findSysroot)
  Lean.searchPathRef.set (extraPaths ++ [dir])
  CanonicalFrontend.serve dir bundledOnly
