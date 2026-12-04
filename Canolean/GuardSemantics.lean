import Lean.Parser.Basic

/-!
# What Lean's whitespace checks compute

`LayoutRules.lean` gives seven guards a meaning. The theorems here are checked
against the parser of the formatter's toolchain. Each of Lean's checks tests
exactly the property the layout rules name, on the position of the next token,
the saved position, and the whitespace recorded after the preceding syntax. A
toolchain that changes one of these checks stops this file from compiling.

Nothing here is about how the parser combines the checks. That is what
`LayoutContract` assumes.
-/

namespace Canolean.GuardSemantics

open Lean Parser

/-- The state passes unchanged when `passes`, and becomes an error otherwise. -/
def check (passes : Bool) (msg : String) (s : ParserState) : ParserState := if passes then s else
  s.mkError msg

/-- Line and column of the next token. -/
def token (c : ParserContext) (s : ParserState) : Position := c.fileMap.toPosition s.pos

/-- A positional check compares the next token with the saved position, and
    passes when none is saved. -/
def compared (c : ParserContext) (relation : Position → Bool) : Bool := match c.savedPos? with
  | none => true
  | some saved => relation (c.fileMap.toPosition saved)

/-! ## `colGt`, `colGe`, `colEq`, `lineEq` -/

theorem checkColGt_eq (msg : String) (c : ParserContext) (s : ParserState) : checkColGtFn msg c s =
    check (compared c fun saved => saved.column < (token c s).column) msg s := by
  unfold checkColGtFn check compared token
  cases c.savedPos? with
    | none =>
      rfl
    | some saved =>
      by_cases h : (c.fileMap.toPosition saved).column < (c.fileMap.toPosition
        s.pos).column <;> simp [h]

theorem checkColGe_eq (msg : String) (c : ParserContext) (s : ParserState) : checkColGeFn msg c s =
    check (compared c fun saved => saved.column ≤ (token c s).column) msg s := by
  unfold checkColGeFn check compared token
  cases c.savedPos? with
    | none =>
      rfl
    | some saved =>
      by_cases h : (c.fileMap.toPosition saved).column ≤ (c.fileMap.toPosition
        s.pos).column <;> simp [h]

theorem checkColEq_eq (msg : String) (c : ParserContext) (s : ParserState) : checkColEqFn msg c s =
    check (compared c fun saved => (token c s).column = saved.column) msg s := by
  unfold checkColEqFn check compared token
  cases c.savedPos? with
    | none =>
      rfl
    | some saved =>
      by_cases h : (c.fileMap.toPosition s.pos).column = (c.fileMap.toPosition
        saved).column <;> simp [h]

theorem checkLineEq_eq (msg : String) (c : ParserContext) (s : ParserState) : checkLineEqFn msg c
    s = check (compared c fun saved => (token c s).line == saved.line) msg s := by
  unfold checkLineEqFn check compared token
  cases c.savedPos? with
    | none =>
      rfl
    | some saved =>
      rfl

/-! ## The saved position -/

/-- `withPosition` runs its parser with the position of the next token saved. -/
theorem withPosition_saves (p : Parser) (c : ParserContext) (s : ParserState) : ∃ inner,
    (withPosition p).fn c s = p.fn inner s ∧ inner.savedPos? = some s.pos := ⟨_, rfl, rfl⟩

/-- `withoutPosition` runs its parser with no position saved. -/
theorem withoutPosition_clears (p : Parser) (c : ParserContext) (s : ParserState) : ∃ inner,
    (withoutPosition p).fn c s = p.fn inner s ∧ inner.savedPos? = none := ⟨_, rfl, rfl⟩

/-- `withPositionAfterLinebreak` saves the position only when the syntax on
    top of the stack ends with a line break, and otherwise keeps the one in
    force. -/
theorem withPositionAfterLinebreak_saves (p : Parser) (c : ParserContext) (s : ParserState) :
    ∃ inner, (withPositionAfterLinebreak p).fn c s = p.fn inner s ∧ inner.savedPos? = if
    checkTailLinebreak s.stxStack.back then some s.pos else c.savedPos? := by
  refine ⟨_, rfl, ?_⟩
  split <;> simp_all

/-! ## `ws`, `noWs`, `linebreak` -/

/-- The whitespace and comments Lean recorded after the last token of `stx`.
    There is none before the first token. -/
def trailing? (stx : Syntax) : Option Substring.Raw := match stx.getTailInfo with
  | .original _ _ trailing _ => some trailing
  | _ => none

theorem checkTailWs_eq (stx : Syntax) : checkTailWs stx = (trailing? stx).any fun text =>
    text.startPos < text.stopPos := by
  unfold checkTailWs trailing?
  split <;> simp_all

theorem checkTailNoWs_eq (stx : Syntax) : checkTailNoWs stx = (trailing? stx).any fun text =>
    text.stopPos == text.startPos := by
  unfold checkTailNoWs trailing?
  split <;> simp_all

theorem checkTailLinebreak_eq (stx : Syntax) : checkTailLinebreak stx = (trailing? stx).any fun
    text => text.contains '\n' := by
  unfold checkTailLinebreak trailing?
  split <;> simp_all

/-- `linebreak` reads the syntax on top of the stack. -/
theorem checkLinebreakBefore_eq (msg : String) (c : ParserContext) (s : ParserState) :
    checkLinebreakBeforeFn msg c s = check (checkTailLinebreak s.stxStack.back) msg s := rfl

end Canolean.GuardSemantics
