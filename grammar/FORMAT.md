# Layout grammar data

`Extract.lean` walks every parser declaration of the pinned Lean toolchain and
writes the layout-relevant skeleton of each one. The formatter derives its
layout rules from `lean.grammar`; the checker verifies the resulting rules.

Regenerate from the repository root with the toolchain in `lean-toolchain`:

```sh
lean grammar/Extract.lean
```

This rewrites `grammar/lean.grammar` and `grammar/lean.vocabulary`. Output
is sorted, so regeneration without a toolchain change produces no diff.

## Scope

The environment is `Init`, `Std`, `Lean` and `Lake` together, a superset of
what any bundled-only file can import. Every constant of type `Parser`,
`TrailingParser`, `ParserDescr` or `TrailingParserDescr` is included, whether
or not it is registered in a syntax category, and scoped entries are included
too. Non-bundled parsers brought into scope via `--lean-path` / `--lake` or
in-file `mixfix`/`notation`/`syntax`/`syntax … := …`/`declare_syntax_cat`
declarations are extracted on demand in the same S-expression format by
`bridge/Frontend.lean`. The checker refuses a module read with syntax in
force that neither the bundled grammar nor on-demand extraction describes.

Three things are added to that:

- The four syntaxes that `bridge/Frontend.lean` can install in `--bundled-only` mode
  (`canoleanEquiv`, `canoleanTop`, `canoleanCoeFunction`, `canoleanCongrBang`).
  `Extract.lean` declares them itself, and the two files must be kept in sync.
- The antiquotation parser of each category, which the category parser tries
  before its leading parsers whenever the input starts with `$`, inside a
  quotation or not. It has no declaration, so it is listed under its kind:
  `(parser "<category>.pseudo.antiquot" ...)`, with a leading `member` line at
  the default priority.
- The tokens of the module header, which Lean reads with the builtin token
  table and these.

## `lean.grammar`

One S-expression per line. Strings use JSON escapes. Names are strings.

Names are written without `«»` escaping, as their components joined by `.`:
`term_+_`, not `«term_+_»`, and `Lean.Parser.Term.let`, not
`Lean.Parser.Term.«let»`. A private name keeps its `_private.<module>.0.` prefix.

The name in `(parser "Decl" BODY)` is the declaration. The syntax kind is the
name in `lead`, `trail` and `node`. For a parser declared with `syntax` the two
usually coincide, but neither is derived from the other.

```
(version "4.36.0")
(chars idFirst 65 90 95 95 ...)            ; scalars that can start an identifier
(chars idRest 33 33 39 39 ...)             ; scalars that can continue one
(token "tok")                              ; every token, including scoped ones
(category "term" default)                  ; every syntax category
(member "term" leading "Decl" 1000 INDEX)  ; category membership, priority and index
(member "term" trailing "Decl" 1000 INDEX)
(parser "Decl" BODY)                       ; one per parser declaration
```

`chars` lists inclusive ranges as pairs of first and last scalar. They are
Lean's `isIdFirst` and `isIdRest`, evaluated on every scalar.

A `category` line ends with the category's `LeadingIdentBehavior`: `default`,
`symbol` or `both`. It decides which leading parsers Lean runs when the next
token is an identifier.

`INDEX` is how Lean indexes the member, read from the first tokens of the
parser itself (`ParserInfo.firstTokens`):

| Form | Meaning |
| --- | --- |
| `(tokens "tok" ...)` | Lean runs the parser only when the next token is one of these. A name such as `ident`, `num` or `str` stands for a token of that kind. |
| `(always)` | Lean cannot tell what the parser starts with and runs it whatever the next token is. |

The antiquotation parser of a category is listed with `(tokens "$")`.

`BODY` is built from:

| Form | Meaning |
| --- | --- |
| `(seq B ...)` | sequence, flattened |
| `(alt B ...)` | ordered choice, flattened |
| `(opt B)` `(many B)` `(many1 B)` | optional and repetition |
| `(many1Unbox B)` | like `many1`, but a single result is not wrapped in a list node |
| `(sepBy B "sep" PSEP allowTrailing)` `(sepBy1 ...)` | separated list; `sep` is trimmed like a symbol and `allowTrailing` is `true` or `false` |
| `(node "kind" B)` | syntax node |
| `(lead "kind" prec B)` | leading node with its precedence |
| `(trail "kind" prec lhsPrec B)` | trailing node |
| `(sym "tok")` | reserved symbol, trimmed |
| `(nonReserved "tok")` | non-reserved symbol, trimmed |
| `(unicode "tok" "ascii")` | symbol with an ASCII alternative |
| `(tok KIND)` | `ident`, `num`, `str`, `char`, `name`, `scientific`, `fieldIdx`, `rawIdent`, `hygieneInfo`, `hexnum`. `fieldIdx`, `rawIdent` and `hexnum` read the text themselves and not the next token: to `rawIdent`, a keyword is an identifier |
| `(rawCh "c")` | raw character, read without the whitespace after it, which is left to the next parser |
| `(raw)` | consumes raw source text into one atom: the text is read by a hand-written function instead of the token table, and the whitespace after it is consumed as for a token |
| `(interpolatedStr B)` | interpolated string with holes parsed by `B` |
| `(cat "category" prec)` | category parser call |
| `(guard G)` | `ws`, `noWs`, `linebreak`, `colGt`, `colGe`, `colEq`, `lineEq` |
| `(scope position B)` | `withPosition` |
| `(scope noPosition B)` | `withoutPosition` |
| `(scope positionAfterLinebreak B)` | `withPositionAfterLinebreak` |
| `(scope open B)` | `withOpen`, `withOpenDecl`: `B` is read with the scoped syntax of the namespaces that the `open` before it names |
| `(atomic B)` `(lookahead B)` `(notFollowedBy B)` | backtracking and lookahead |
| `(forbid "tok" B)` `(unforbid B)` | `withForbidden`, `withoutForbidden`; for `withForbiddens` the tokens are joined by a space |
| `(checkPrec n)` `(checkLhsPrec n)` `(setLhsPrec n)` | bare precedence checks |
| `(pushNone)` | pushes an empty node |
| `(eps)` | always succeeds; consumes nothing and pushes nothing |
| `(check)` | `checkStackTop`: consumes nothing, and fails or not by the kind of the preceding node, whatever the layout |
| `(recover B)` | `recover`: `B`, except that where `B` fails a hand-written function skips ahead and parsing goes on with the error recorded |
| `(eoi)` | succeeds only at the end of the input; consumes nothing and pushes nothing |
| `(error "msg")` | always fails, for example `errorAtSavedPos` |
| `(ref "Decl")` | another parser declaration, which has its own `parser` line |
| `(unknown "text")` | a parser the extractor does not understand; `text` names the combinator or parser function |

A nullary parser constant is a `ref`, unless it is one of the leaves above: the
token parsers (`ident` is `(tok ident)`), `pushNone`, `eoi`, and the parsers
that do nothing (`skip` and the pretty-printer hints, which are `(eps)` and
vanish from a `seq`).

Some wrappers are left out of the skeletons:

- Pretty-printer hints (`ppSpace`, `ppIndent`, ...), caching, `setExpected`,
  tracing and the quotation depth. They change neither what a parser reads
  nor the nodes it produces.
- `withSetOption` and `withSetOptionValue`, which set an option for the
  syntax after `set_option … in`. The parsers of the bundled libraries look
  at three options. `internal.parseQuotWithCurrentStage` chooses whether a
  quotation is parsed by the compiled parsers or by interpreting their
  declarations, which are the same parsers. `doc.verso` and
  `doc.verso.module` choose between the two parsers of a documentation
  comment, both of which the skeleton lists (see `ifVerso` below). Beyond
  that, the options only go to the interpreter and to the lookup of a parser
  by name in `parserOfStack`, which is `unknown`.
- Antiquotation support (`withAntiquot`, `tokenWithAntiquot`, the splices of
  `many`, `optional` and `sepBy`). These do change what is read, and by
  layout: `(a)% $n` is not `(a) % $n`. But every antiquotation parser reads
  a `$` and then requires that no whitespace follows it. The checker keeps
  whitespace after each `$` that starts no antiquotation, and takes care at
  the ones that do. Only the antiquotation parser of each category is
  described, as said above.

Parameterised helpers such as `many1Indent`, `sepByIndent` and `optSemicolon`
are unfolded, so their guards and scopes appear explicitly.

Four combinators are written in terms of other forms:

- `ifVerso` and `ifVersoModuleDocs`, which pick one of two parsers by an option,
  are the `alt` of the two. The first reads a documentation comment as markup
  and is `unknown`: in core mode, the checker derives nothing for a module in
  which Lean took it (with `--ext verso`, the driver extension handles the
  opaque Verso node instead). The second reads the comment as one piece of
  text.
- `checkNoImmediateColon`, which fails if the previous token has no trailing
  whitespace and the next character is `:`, is
  `(notFollowedBy (seq (guard noWs) (rawCh ":")))`.
- `interpolatedStr p` parses its holes without the saved position, so its body
  is `(scope noPosition B)`.

A parser that is written directly as a function, and that none of the forms
describes, is `unknown`. The formatter refuses a module if it cannot account
for an unknown parser in the derivation of its layout rules.

To find parser declarations with whitespace guards or position scopes:

```sh
rg '^\(parser .*\((guard|scope) ' grammar/lean.grammar
```

## `lean.vocabulary`

The names of `lean.grammar`'s `token` and `member` lines again, one to a line
and without quotes:

```
token tok
member category Decl
```

Which of them are in force changes within a file: scoped syntax comes and goes
with the namespaces it opens. Lean's side of the formatter
(`bridge/Frontend.lean`) reports each grammar it read with as a set of
positions in this list, the tokens and the members counted apart from 0. Both
sides are built with the file, and the formatter refuses to start if the two
were built with different ones. A name not in the list is reported in full
and extracted on demand when possible; if no valid skeleton can be extracted,
the checker refuses the module.

A name is a field of its line, so the extractor fails if one is empty or has
whitespace in it.
