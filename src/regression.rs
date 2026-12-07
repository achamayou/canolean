use crate::frontend::Frontend;
use crate::source::{ItemKind, Module};
use crate::{ErrorKind, Formatter};

#[test]
fn equivalent_layouts_have_identical_canonical_output() {
    let mut formatter = Formatter::new().unwrap();
    let expected = "def inc (x : Nat) : Nat := x + 1\n";
    for source in [
        "def   inc ( x : Nat ) : Nat := x+1",
        "def inc\n    (x : Nat)\n    : Nat :=\n  x + 1\n\n",
        "    def inc (x : Nat) : Nat := x + 1\n",
        expected,
    ] {
        assert_eq!(formatter.format(source).unwrap(), expected);
    }
    formatter.finish().unwrap();
}

#[test]
fn binders_parentheses_arrows_literals_and_by_blocks_are_supported() {
    let cases = [
        (
            "abbrev identity { α : Type } ( x : α ) := x",
            "abbrev identity {α : Type} (x : α) := x\n",
        ),
        (
            "example : Nat := ( Nat.succ   1 )",
            "example : Nat := (Nat.succ 1)\n",
        ),
        (
            "def ar : Nat -> Nat := Nat.succ",
            "def ar : Nat -> Nat := Nat.succ\n",
        ),
        (
            "def ar : Nat → Nat := Nat.succ",
            "def ar : Nat → Nat := Nat.succ\n",
        ),
        (
            "theorem reflex (x : Nat) : x=x := by rfl",
            "theorem reflex (x : Nat) : x = x := by\n  rfl\n",
        ),
        (
            "theorem self : True := by\n       exact True.intro",
            "theorem self : True := by\n  exact True.intro\n",
        ),
        ("def scale x := (x-1)*2", "def scale x := (x - 1) * 2\n"),
        ("def pi := 3.14", "def pi := 3.14\n"),
        (
            "def raw := r#\"-- /- α -/\nunchanged\"#",
            "def raw := r#\"-- /- α -/\nunchanged\"#\n",
        ),
        (
            "def choose ( x y : Nat ) := x",
            "def choose (x y : Nat) := x\n",
        ),
    ];
    let mut formatter = Formatter::new().unwrap();
    for (source, expected) in cases {
        let output = formatter.format(source).unwrap();
        assert_eq!(output, expected, "{source}");
        assert_eq!(formatter.format(&output).unwrap(), output);
    }
    formatter.finish().unwrap();
}

#[test]
fn complete_normalized_syntax_and_exact_ordered_items_survive_reparsing() {
    let source = concat!(
        "/- α /- nested\tcomment -/ remains\nexact -/\n",
        "def text : String := \"-- not a comment /- α -/ \\\"quoted\\\"\\n\"\n",
        "-- between declarations\n",
        "def c : Char := 'α' /- tail -/\n",
    );
    let mut frontend = Frontend::start(false).unwrap();
    let original = Module::from_parsed(source, frontend.parse(source).unwrap()).unwrap();
    let mut formatter = Formatter {
        frontend,
        extensions: crate::ext::Extensions::new(),
    };
    let output = formatter.format(source).unwrap();
    let reparsed =
        Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
    assert!(original.same_contents(&reparsed));
    assert_eq!(
        original
            .items
            .iter()
            .filter(|item| item.kind != ItemKind::Token)
            .map(|item| item.text.as_str())
            .collect::<Vec<_>>(),
        [
            "/- α /- nested\tcomment -/ remains\nexact -/",
            "-- between declarations",
            "/- tail -/",
        ]
    );
    assert!(output.contains("\"-- not a comment /- α -/ \\\"quoted\\\"\\n\""));
    assert!(output.contains("'α'"));
    assert_eq!(formatter.format(&output).unwrap(), output);
    formatter.finish().unwrap();
}

#[test]
fn comments_stay_in_their_token_gaps_and_line_comments_terminate() {
    let mut formatter = Formatter::new().unwrap();
    for source in [
        "def x := 1 /- tag -/ + 2\n",
        "def x := 1 + /- tag -/ 2\n",
        "def x := 1 -- tag\n  + 2\n",
        "def x := -- body\n    1\n",
        "-- leading\ndef x := 1\n",
        "def x := (/- inside -/ 1) -- tail",
    ] {
        let original =
            Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
        let output = formatter.format(source).unwrap();
        let reparsed =
            Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
        assert!(original.same_contents(&reparsed), "{source}");
        assert_eq!(formatter.format(&output).unwrap(), output);
    }
    let before_operator = formatter.format("def x := 1 /- tag -/ + 2").unwrap();
    let after_operator = formatter.format("def x := 1 + /- tag -/ 2").unwrap();
    assert_ne!(before_operator, after_operator);
    formatter.finish().unwrap();
}

#[test]
fn unicode_line_width_wraps_at_exactly_one_hundred_scalars() {
    let mut formatter = Formatter::new().unwrap();
    let exactly_one_hundred = format!("def α := {}\n", "β".repeat(91));
    assert_eq!(
        exactly_one_hundred.lines().next().unwrap().chars().count(),
        100
    );
    assert_eq!(
        formatter.format(&exactly_one_hundred).unwrap(),
        exactly_one_hundred
    );
    let too_wide = format!("def α := {}\n", "β".repeat(92));
    let expected = format!("def α :=\n  {}\n", "β".repeat(92));
    assert_eq!(formatter.format(&too_wide).unwrap(), expected);
    assert_eq!(formatter.format(&expected).unwrap(), expected);
    formatter.finish().unwrap();
}

#[test]
fn global_rank_selects_the_latest_equally_good_break() {
    let a = "a".repeat(70);
    let b = "b".repeat(15);
    let c = "c".repeat(15);
    let source = format!("def f := {a} {b} {c}\n");
    let expected = format!("def f := {a} {b}\n  {c}\n");
    let mut formatter = Formatter::new().unwrap();
    assert_eq!(formatter.format(&source).unwrap(), expected);
    assert_eq!(formatter.format(&expected).unwrap(), expected);
    formatter.finish().unwrap();
}

#[test]
fn zero_violations_take_priority_over_eliminating_overflow() {
    let name = "x".repeat(120);
    let source = format!("def {name} := 1");
    let expected = format!("def {name} :=\n  1\n");
    let mut formatter = Formatter::new().unwrap();
    assert_eq!(formatter.format(&source).unwrap(), expected);
    assert_eq!(formatter.format(&expected).unwrap(), expected);
    formatter.finish().unwrap();
}

#[test]
fn empty_files_and_comment_only_files_round_trip() {
    let mut formatter = Formatter::new().unwrap();
    for (source, expected) in [
        ("", ""),
        (" \n\n ", ""),
        ("-- comment", "-- comment\n"),
        (" /- nested /- α -/ -/ ", "/- nested /- α -/ -/\n"),
    ] {
        assert_eq!(formatter.format(source).unwrap(), expected);
        assert_eq!(formatter.format(expected).unwrap(), expected);
    }
    formatter.finish().unwrap();
}

#[test]
fn unsupported_syntax_changing_commands_do_not_get_skipped() {
    let mut formatter = Formatter::new().unwrap();
    for source in [
        "macro \"magic\" : term => `(1)\ndef x := magic\n",
        "syntax \"magic_cmd\" : command\nmagic_cmd\n",
        "set_option autoImplicit false in\ndef x := 1\n",
        "mutual\n  def x := 1\n  #eval 1\nend\n",
        "#eval 1\n",
    ] {
        let error = formatter.format(source).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Unsupported, "{source}: {error}");
    }
    assert_eq!(formatter.format("def x := 1").unwrap(), "def x := 1\n");
    formatter.finish().unwrap();
}

#[test]
fn parse_errors_are_explicit() {
    let mut formatter = Formatter::new().unwrap();
    assert_eq!(
        formatter.format("def x := (").unwrap_err().kind,
        ErrorKind::Parse
    );
    assert_eq!(
        formatter.format("def x :=\t1").unwrap_err().kind,
        ErrorKind::Parse
    );
    assert_eq!(formatter.format("def x := 1").unwrap(), "def x := 1\n");
    formatter.finish().unwrap();
}

#[test]
fn crlf_inputs_are_canonicalised_to_lf() {
    let mut formatter = Formatter::new().unwrap();
    for (crlf, expected) in [
        ("def  x:=1\r\n", "def x := 1\n"),
        (
            "def text := \"first\r\nsecond\"\r\n",
            "def text := \"first\nsecond\"\n",
        ),
        (
            "/- first\r\nsecond -/\r\ndef  x:=1\r\n",
            "/- first\nsecond -/ def x := 1\n",
        ),
        (
            "/-- doc\r\nline -/\r\ndef  x:=1\r\n",
            "/-- doc\nline -/\ndef x := 1\n",
        ),
        ("-- tail\r\n", "-- tail\n"),
    ] {
        let output = formatter.format(crlf).unwrap();
        assert_eq!(output, expected);
        assert!(!output.contains('\r'));
        assert_eq!(formatter.format(expected).unwrap(), output);
        assert!(formatter.reparses_identically(crlf, &output).unwrap());
    }
    // Isolated carriage returns and non-idempotent `\r\r\n` remain rejected.
    assert_eq!(
        formatter.format("def x := 1\r\r\n").unwrap_err().kind,
        ErrorKind::Parse
    );
    for source in [
        "-- comment ending in a lone CR\r",
        "-- comment ending in CR+CRLF\r\r\n",
        "def text := \"first\r\r\nsecond\"\n",
        "/- first\r\r\nsecond -/\ndef x := 1\n",
    ] {
        let error = formatter.format(source).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Unsupported, "{source}: {error}");
        assert!(
            error.to_string().contains("carriage return"),
            "{source}: {error}"
        );
    }
    formatter.finish().unwrap();
}

#[test]
fn a_trailing_carriage_return_is_refused_rather_than_changed() {
    let source = "-- comment ending in a lone CR\r";
    let mut formatter = Formatter::new().unwrap();
    let parsed = formatter.frontend.parse(source).unwrap();
    let original = Module::from_parsed(source, parsed).unwrap();
    assert_eq!(original.items[0].text, source);
    let error = formatter.format(source).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(error.to_string().contains("carriage return"), "{error}");
    formatter.finish().unwrap();
}

#[test]
fn imported_modules_support_functions_and_substantial_proofs() {
    let source = include_str!("../examples/Imported.lean");
    let mut formatter = Formatter::new().unwrap();
    let original = Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
    let output = formatter.format(source).unwrap();
    let reparsed =
        Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
    assert!(original.same_contents(&reparsed));
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(output.contains("import Std\n\nnamespace"));
    assert!(output.contains("  intro h\n  have hp"));
    formatter.finish().unwrap();
}

#[test]
fn expanded_builtins_preserve_syntax_and_canonicalize_layout() {
    let mut formatter = Formatter::new().unwrap();
    for (source, expected) in [
        (
            "section S\nvariable { a:Type } [ Inhabited a ]\ninductive I ( a:Type ) where\n| nil\n| cons (x:a) : I a\nstructure Pair where\n    x : Nat\n    y:Nat:=0\ninstance : Inhabited Pair where\n    default:={ x:=0 }\ninstance named : Inhabited Nat := inferInstance\nend S",
            "section S\n\nvariable {a : Type} [Inhabited a]\n\ninductive I (a : Type) where\n  | nil\n  | cons (x : a) : I a\n\nstructure Pair where\n  x : Nat\n  y : Nat := 0\n\ninstance : Inhabited Pair where\n  default := {x := 0}\n\ninstance named : Inhabited Nat := inferInstance\n\nend S\n",
        ),
        (
            "def f:∀ ( x:Int ), Int := fun ( x : Int ) => - -x\ndef g (s:S) := { s with x:=[- 1, 2], y }\ndef empty := [ ]",
            "def f : ∀ (x : Int), Int := fun (x : Int) => - -x\n\ndef g (s : S) := {s with\n  x := [-1, 2],\n  y}\n\ndef empty := []\n",
        ),
        (
            "def f : Id Nat := do\n    let x:=1\n    let y ← pure x\n    return y\ndef g := do { let x := 1; pure x }\ntheorem t : 1=1 := calc\n    1=1:=rfl\n    _=1:=by rfl",
            "def f : Id Nat := do\n  let x := 1\n  let y ← pure x\n  return y\n\ndef g := do {\n  let x := 1;\n  pure x\n}\n\ntheorem t : 1 = 1 := calc\n  1 = 1 := rfl\n  _ = 1 := by\n    rfl\n",
        ),
        (
            "example (m n : Nat) : True := by\n    cases m\n    induction n with\n    | zero => exact True.intro\n    | succ n ih =>\n        exact ih",
            "example (m n : Nat) : True := by\n  cases m\n  induction n with\n    | zero =>\n      exact True.intro\n    | succ n ih =>\n      exact ih\n",
        ),
        (
            "variable (x : Nat Nat)\ninstance : Nat := 1\nexample (x : Bool) : True := by\n  cases h : x with\n  | false => -- keep this comment\n    exact True.intro\n  | true => exact True.intro",
            "variable (x : Nat Nat)\n\ninstance : Nat := 1\n\nexample (x : Bool) : True := by\n  cases h : x with\n    | false => -- keep this comment\n      exact True.intro\n    | true =>\n      exact True.intro\n",
        ),
    ] {
        let output = formatter.format(source).unwrap();
        assert_eq!(output, expected);
        assert_eq!(formatter.format(expected).unwrap(), output);
        let original =
            Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
        let formatted =
            Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
        assert!(original.same_contents(&formatted));
    }
    formatter.finish().unwrap();
}

#[test]
fn extended_declarations_have_canonical_layout() {
    let mut formatter = Formatter::new().unwrap();
    for (source, expected) in [
        (
            "structure Child (α:Type) extends p:Parent α ,Other where\n       count:Nat\n  deriving Repr , Inhabited\ninductive Choice where\n| left\n| right\n  deriving Repr\nderiving instance DecidableEq, BEq for Child, Choice",
            "structure Child (α : Type) extends p : Parent α, Other where\n  count : Nat\nderiving Repr, Inhabited\n\ninductive Choice where\n  | left\n  | right\nderiving Repr\n\nderiving instance DecidableEq, BEq for Child, Choice\n",
        ),
        (
            "def f : Nat→Nat→Nat\n| 0,n|n,0 =>n\n| (Nat.succ n),m => by\n    exact f n m\nderiving Inhabited\ndef g (n m : Nat) := match n,m with\n| 0,m => m\n| n,_=> n",
            "def f : Nat → Nat → Nat\n  | 0, n | n, 0 => n\n  | (Nat.succ n), m => by\n    exact f n m\nderiving Inhabited\n\ndef g (n m : Nat) := match n , m with\n  | 0, m => m\n  | n, _ => n\n",
        ),
        (
            "structure Fields where\n    make::\n    (x y:Nat)\n    {α:Type}\n    [inst:Inhabited α]\n    (z:Nat:=0)\nclass Blank where\n    build::",
            "structure Fields where\n  make ::\n  (x y : Nat)\n  {α : Type}\n  [inst : Inhabited α]\n  (z : Nat := 0)\n\nclass Blank where\n  build ::\n",
        ),
        (
            "coinductive Always : Prop where\n| step (h:Always) : Always\nclass   inductive Witness (α:Type) where\n    | intro (value:α)\ninductive Signal where\n| on\n| off\nwith\n    code:Signal → Nat\n    | Signal.on=>1\n    | Signal.off=>0\n    label : Signal → String\n    | Signal.on => \"on\"\n    | Signal.off => \"off\"\nderiving Repr",
            "coinductive Always : Prop where\n  | step (h : Always) : Always\n\nclass inductive Witness (α : Type) where\n  | intro (value : α)\n\ninductive Signal where\n  | on\n  | off\nwith\n  code : Signal → Nat\n    | Signal.on => 1\n    | Signal.off => 0\n  label : Signal → String\n    | Signal.on => \"on\"\n    | Signal.off => \"off\"\nderiving Repr\n",
        ),
    ] {
        let output = formatter.format(source).unwrap();
        assert_eq!(output, expected);
        assert_eq!(formatter.format(&output).unwrap(), output);
        let original =
            Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
        let formatted =
            Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
        assert!(original.same_contents(&formatted));
    }
    formatter.finish().unwrap();
}

#[test]
fn where_helpers_preserve_layout_structure() {
    let mut formatter = Formatter::new().unwrap();
    for (source, expected) in [
        (
            "def f (n:Nat):Nat := go n where\n    -- Keep this before the helper.\n    go (x:Nat) : Nat := inc x ; inc y := y+1",
            "def f (n : Nat) : Nat := go n\nwhere -- Keep this before the helper.\n  go (x : Nat) : Nat := inc x;\n  inc y := y + 1\n",
        ),
        (
            "def f : Nat → Nat\n| n => go n\nwhere\n    go : Nat → Nat\n    | 0 => 0\n    | Nat.succ k => go k\n    termination_by structural n => n",
            "def f : Nat → Nat\n  | n => go n\nwhere\n  go : Nat → Nat\n    | 0 => 0\n    | Nat.succ k => go k\n  termination_by structural n => n\n",
        ),
        (
            "instance : Inhabited Nat where\n    default := zero\n  where\n    zero:=0",
            "instance : Inhabited Nat where\n  default := zero\nwhere\n  zero := 0\n",
        ),
        (
            "def f := go\nwhere\n  @[simp] go := 0\n",
            "def f := go\nwhere\n  @[simp]\n  go := 0\n",
        ),
    ] {
        let output = formatter.format(source).unwrap();
        assert_eq!(output, expected);
        assert_eq!(formatter.format(&output).unwrap(), output);
        let original =
            Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
        let formatted =
            Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
        assert!(original.same_contents(&formatted));
    }
    formatter.finish().unwrap();
}

#[test]
fn where_finally_formats_holes_and_tactic_blocks() {
    let mut formatter = Formatter::new().unwrap();
    for (source, expected) in [
        (
            "def f:Nat := ?_ where\n    helper:=42\n finally exact helper",
            "def f : Nat := ?_\nwhere\n  helper := 42\nfinally\n  exact helper\n",
        ),
        (
            "def f : Nat := ?answer where\n    helper := 42\nfinally\n    | answer=> -- proof comment\n        exact helper",
            "def f : Nat := ?answer\nwhere\n  helper := 42\nfinally\n  | answer => -- proof comment\n    exact helper\n",
        ),
        (
            "def f : Nat := ?answer where\n    helper := 42\nfinally\n    exact helper\n    | answer => exact helper",
            "def f : Nat := ?answer\nwhere\n  helper := 42\nfinally\n  exact helper\n  | answer =>\n    exact helper\n",
        ),
    ] {
        let output = formatter.format(source).unwrap();
        assert_eq!(output, expected);
        assert_eq!(formatter.format(&output).unwrap(), output);
        let before =
            Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
        let after =
            Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
        assert!(before.same_contents(&after));
    }
    formatter.finish().unwrap();
}

#[test]
fn termination_hints_are_dedented_and_preserve_proof_syntax() {
    let mut formatter = Formatter::new().unwrap();
    let source = "def step (n : Nat) : Nat := step (n-1)\n  termination_by n\n  decreasing_by -- preserve the proof comment\n    apply Nat.pred_lt\n    exact n\ndef count : Nat → Nat\n| 0=>0\n| Nat.succ k=> count k\n  termination_by structural n=>n\ndef guess (n : Nat) := guess n\n  termination_by?";
    let expected = "def step (n : Nat) : Nat := step (n - 1)\ntermination_by n\ndecreasing_by -- preserve the proof comment\n  apply Nat.pred_lt\n  exact n\n\ndef count : Nat → Nat\n  | 0 => 0\n  | Nat.succ k => count k\ntermination_by structural n => n\n\ndef guess (n : Nat) := guess n\ntermination_by?\n";
    let output = formatter.format(source).unwrap();
    assert_eq!(output, expected);
    assert_eq!(formatter.format(&output).unwrap(), output);
    let original = Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
    let formatted =
        Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
    assert!(original.same_contents(&formatted));
    assert_eq!(
        formatter
            .format("def f (n : Nat) : Nat := f n\ntermination_by n\ndecreasing_by decide\n")
            .unwrap(),
        "def f (n : Nat) : Nat := f n\ntermination_by n\ndecreasing_by\n  decide\n"
    );
    formatter.finish().unwrap();
}

#[test]
fn fixpoint_suffixes_preserve_monotonicity_proofs() {
    let mut formatter = Formatter::new().unwrap();
    let source = "def loop (n:Nat) : Option Nat := loop n\n   partial_fixpoint\ndef p (n:Nat) : Prop := p n\n  inductive_fixpoint monotonicity by\n      -- Keep the proof comment.\n      exact monotoneP\ndef q : Nat → Prop\n| n=> q n\n coinductive_fixpoint monotonicity monotoneQ";
    let expected = "def loop (n : Nat) : Option Nat := loop n\npartial_fixpoint\n\ndef p (n : Nat) : Prop := p n\ninductive_fixpoint monotonicity by -- Keep the proof comment.\n  exact monotoneP\n\ndef q : Nat → Prop\n  | n => q n\ncoinductive_fixpoint monotonicity monotoneQ\n";
    let output = formatter.format(source).unwrap();
    assert_eq!(output, expected);
    assert_eq!(formatter.format(&output).unwrap(), output);
    let before = Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
    let after = Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
    assert!(before.same_contents(&after));
    formatter.finish().unwrap();
}

#[test]
fn formats_its_own_specification() {
    let source = include_str!("../Canolean/CanonicalLeanSource.lean");
    let mut formatter = Formatter::new().unwrap();
    let original = Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
    let output = formatter.format(source).unwrap();
    let formatted =
        Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
    assert!(original.same_contents(&formatted));
    assert_eq!(formatter.format(&output).unwrap(), output);
    formatter.finish().unwrap();
}

#[test]
fn expanded_grammar_round_trips() {
    let mut formatter = Formatter::new().unwrap();
    for (source, snippets) in [
        (
            "universe u v\n@[simp,inline] private def f.{w} ⦃α:Type w⦄ (n:Nat:=0) := n\naxiom a : Sort u\nopaque b : Nat := 0\nmutual\n def c := d\n def d := c\nend",
            &[
                "@[simp, inline]\nprivate def f.{w} ⦃α : Type w⦄ (n : Nat := 0)",
                "mutual\n  def c := d\n  def d := c\nend",
            ][..],
        ),
        (
            "def f := ((1,2),#[1,2],g (x:=2),a[ 0 ],a[0]?,a[0]!,(x).1,(x).f,X.{u,max u v},⟨1,2⟩)\ndef g (xs : List Nat) := match xs with\n | x::rest => x\n | [] => 0",
            &[
                "((1, 2), #[1, 2], g (x := 2), a[0], a[0]?, a[0]!, (x).1, (x).f, X.{u, max u v}, ⟨1, 2⟩)",
                "| x :: rest => x",
            ][..],
        ),
        (
            "def f := do\n let mut x := 0\n x := 1\n x ← g\n if x then\n  pure x\n else if y then\n  pure y\n else\n  pure z\n for y in ys do\n  break\n try\n  pure x\n catch e : E =>\n  pure e\n finally\n  pure ()",
            &[
                "  x := 1\n  x ← g",
                "  else if y then\n    pure y\n  else",
                "  for y in ys do\n    break",
                "  catch e : E =>\n    pure e\n  finally\n    pure ()",
            ][..],
        ),
        (
            "import Lean\nexample : True := by { constructor; first | omega | rfl }\nexample (h : P) : P := by\n rcases h with ⟨a, b | c⟩\n cases h <;> (try omega)\n case foo h => exact h\n · exact h",
            &[
                "by {\n  constructor;",
                "rcases h with ⟨a, b | c⟩",
                "case foo h =>\n    exact h",
                "·\n    exact h",
            ][..],
        ),
        (
            "def f := let (x,y) := p; x+y\ndef run := do\n while keepGoing do\n   continue\n match x with\n | some n => pure n\n | none => pure 0\nexample : P := by\n rintro ⟨a, _⟩\n all_goals assumption",
            &[
                "let (x, y) := p; x + y",
                "  while keepGoing do\n    continue",
                "  match x with\n    | some n =>\n      pure n",
                "rintro ⟨a, _⟩\n  all_goals\n    assumption",
            ][..],
        ),
    ] {
        let output = formatter
            .format(source)
            .unwrap_or_else(|error| panic!("{error}\n{source}"));
        for snippet in snippets {
            assert!(
                output.contains(snippet),
                "{snippet:?} missing in:\n{output}"
            );
        }
        assert_eq!(formatter.format(&output).unwrap(), output);
        let before =
            Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
        let after =
            Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
        assert!(before.same_contents(&after));
    }
    formatter.finish().unwrap();
}

#[test]
fn ccf_tactic_syntax_round_trips() {
    let mut formatter = Formatter::new().unwrap();
    for (source, snippets) in [
        (
            "example : P := by\n by_cases h:x=y <;> (try subst x)\n · unfold F G at h ⊢\n   split at h <;> rename_i z _\n   next a=> exists a, witness\n · have := h -- anonymous hypothesis\n   exfalso\n   exact this",
            &[
                "by_cases h : x = y <;>",
                "unfold F G at h ⊢",
                "split at h <;> rename_i z _",
                "next a =>\n      exists a, witness",
                "have := h -- anonymous hypothesis",
            ][..],
        ),
        (
            "example : P := by\n simp (config:={decide:=true}) only [←h,-old, *] at h |-\n dsimp only [F,G] at *\n simp_all only [F]\n generalize eq:f x=y,g y=z at h ⊢\n rwa [<-eq] at h\n decide +kernel -revert",
            &[
                "simp (config := {decide := true}) only [← h, -old, *] at h |-",
                "dsimp only [F, G] at *",
                "simp_all only [F]",
                "generalize eq : f x = y, g y = z at h ⊢",
                "rwa [<- eq] at h",
                "decide +kernel -revert",
            ][..],
        ),
        (
            "example : P := by\n simp (disch:=first | assumption | rfl) only [h]\n rw (occs:=.pos [1]) [←h] at ⊢\n change Q at *\n exact ⟨by decide +kernel⟩",
            &[
                "simp (disch :=\n    first\n      |\n        assumption\n      |\n        rfl\n  ) only [h]",
                "rw (occs := .pos [1]) [← h] at ⊢",
                "change Q at *",
                "decide +kernel",
            ][..],
        ),
    ] {
        let before =
            Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
        let output = formatter
            .format(source)
            .unwrap_or_else(|error| panic!("{error}\n{source}"));
        for snippet in snippets {
            assert!(
                output.contains(snippet),
                "{snippet:?} missing in:\n{output}"
            );
        }
        let after =
            Module::from_parsed(&output, formatter.frontend.parse(&output).unwrap()).unwrap();
        assert!(before.same_contents(&after));
        assert_eq!(formatter.format(&output).unwrap(), output);
    }
    formatter.finish().unwrap();
}

#[test]
fn hundreds_of_flexible_boundaries_do_not_require_exhaustive_enumeration() {
    let mut source = String::from("import Std\nnamespace Many\n");
    for i in 0..80 {
        source.push_str(&format!("def f{i} ( n : Nat ) : Nat := n+1\n"));
    }
    source.push_str("end Many\n");
    let mut formatter = Formatter::new().unwrap();
    let output = formatter.format(&source).unwrap();
    assert!(output.contains("def f79 (n : Nat) : Nat := n + 1\n"));
    assert_eq!(formatter.format(&output).unwrap(), output);
    formatter.finish().unwrap();
}

#[test]
fn parsed_context_is_reset_between_modules_and_failed_imports_are_errors() {
    let mut formatter = Formatter::new().unwrap();
    assert_eq!(
        formatter
            .format("import MissingCanoleanModule\n")
            .unwrap_err()
            .kind,
        ErrorKind::Parse
    );
    let nested = "import Std\nnamespace One\nnamespace Two\ndef x := 1\nend Two\nend One\n";
    let first = formatter.format(nested).unwrap();
    assert!(first.contains("namespace One\n\nnamespace Two\n"));
    assert_eq!(formatter.format("def x := 1").unwrap(), "def x := 1\n");
    assert_eq!(formatter.format(nested).unwrap(), first);
    formatter.finish().unwrap();
}

#[test]
fn module_headers_sections_and_authored_indentation_do_not_steer_layout() {
    let mut formatter = Formatter::new().unwrap();
    for source in [
        "module\nimport Std\ndef x := 1\n",
        "prelude\nimport Init\ndef x := 1\n",
        "import Std\nsection S\ndef x := 1\nend S\n",
    ] {
        let output = formatter.format(source).unwrap();
        assert_eq!(formatter.format(&output).unwrap(), output);
    }
    let original = "import Std\nnamespace Demo\ntheorem t (p : Prop) : p → p := by\n  intro h\n  have hp : p := by\n    exact h\n  exact hp\nend Demo\n";
    let different = "import   Std\n\nnamespace Demo\n\n theorem t ( p : Prop ) : p → p := by\n      intro h\n      have hp : p := by\n          exact h\n      exact hp\n\nend Demo\n";
    assert_eq!(
        formatter.format(original).unwrap(),
        formatter.format(different).unwrap()
    );
    formatter.finish().unwrap();
}

#[test]
fn a_trailing_parser_that_lost_must_keep_losing() {
    let mut formatter = Formatter::new().unwrap();
    let rules = formatter
        .layout_rules(
            "def f (p : Nat × Nat) (xs : Array Nat) := g p.1 xs[0] [p.2]\ndef h (xs : Array Nat) := xs[0]\n",
        )
        .unwrap();
    // `xs[0]` is an element of `xs` and `[p.2]` another argument only while
    // something separates the two: `xs[0][p.2]` is an element of `xs[0]`.
    let expected = "Lean.Parser.Term.app (not term__[_]): not NoWs between `]` and `[`";
    assert!(
        rules
            .iter()
            .any(|(proved, rule)| *proved && rule.starts_with(expected)),
        "{expected}: {rules:#?}"
    );
    // `p.2` is a projection only while nothing separates its tokens, and
    // `xs[0]` an element only while nothing separates `xs` from `[`: with a
    // space, each would be an application. The guards of the parsers that
    // won say so already, and no rule about the application is needed.
    for expected in [
        "Lean.Parser.Term.proj: NoWs between `p` and `.`",
        "Lean.Parser.Term.proj: NoWs between `.` and `2`",
        "term__[_]: NoWs between `xs` and `[`",
    ] {
        assert!(
            rules
                .iter()
                .any(|(proved, rule)| *proved && rule.starts_with(expected)),
            "{expected}: {rules:#?}"
        );
    }
    assert!(
        !rules
            .iter()
            .any(|(_, rule)| rule.contains("(not Lean.Parser.Term.app)")),
        "{rules:#?}"
    );
    formatter.finish().unwrap();
}

#[test]
fn a_leading_parser_that_lost_must_keep_losing() {
    use crate::layout_core::Guard;
    let source = "def k := (. f)\n";
    let mut formatter = Formatter::new().unwrap();
    let module = Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap();
    let mut tokens: Vec<_> = (0..module.items.len())
        .filter(|&index| module.items[index].kind == ItemKind::Token)
        .collect();
    tokens.push(module.items.len());
    let grammar = crate::grammar::Grammar::bundled().unwrap();
    let clauses = crate::obligations::analyze(
        grammar,
        &module.tree,
        &tokens,
        &module.reading,
        &module.items,
        &crate::ext::Extensions::new(),
        &[],
    )
    .unwrap();
    // `. f` applies `·` to `f`. Without the space Lean reads the dotted
    // identifier `.f`, whose parser lost here only because of the space.
    let dot = module
        .items
        .iter()
        .position(|item| item.text == ".")
        .unwrap();
    let kept_apart = clauses.iter().any(|clause| {
        matches!(clause.atoms.as_slice(), [atom]
            if atom.guard == Guard::NoWs && !atom.expect && atom.anchor == Some(dot) && atom.token == dot + 1)
    });
    assert!(kept_apart, "{clauses:#?}");
    formatter.finish().unwrap();
}

/// A parser that lost is followed through the terms it would read. After
/// `if`, Lean also tries `if c then …` with `let some hd1 := g; h1` for `c`.
/// That is a term only when `h1` starts a line no further right than `let`,
/// so that it ends the value `g` instead of being its argument.
#[test]
fn a_parser_that_lost_is_followed_through_the_terms_it_reads() {
    let mut formatter = Formatter::new().unwrap();
    let source = "def f (g : Nat → Option Nat) (h1 : Nat) : Nat :=\n  if let some hd1 := g h1 then hd1 else 0\n";
    let rules = formatter.layout_rules(source).unwrap();
    let expected = "Lean.Parser.Command.declValSimple (not termIfThenElse): \
        ColGt at `h1` [\" \", \"\\n      \"] against `let` [\" \"] or not Linebreak between `g` and `h1`";
    assert!(
        rules
            .iter()
            .any(|(proved, rule)| *proved && rule.starts_with(expected)),
        "{rules:#?}"
    );
    // Any wrap offered for `g h1` stays strictly right of `let`, so the losing parse cannot win.
    let wrapped = "def decode (uri : String) (rawBytes : ByteArray) (i : Nat) (decoded : ByteArray) : ByteArray × Nat :=\n  \
        if let some firstHexDigit := hexDigitToUInt8AndSomeMoreLettersToFillTheLine? (rawBytes.get! (i + 1)) then (decoded.push firstHexDigit, i + 3) else (decoded, i + 1)\n";
    for layout in formatter.candidate_layouts(wrapped, 7, 12).unwrap() {
        assert!(
            formatter.reparses_identically(wrapped, &layout).unwrap(),
            "{layout}"
        );
    }
    formatter.finish().unwrap();
}

/// Two parsers that read equally far do not make the result ambiguous when
/// one has the higher priority: `rwa … at h` is read by the `rwa` tactic and
/// not by the low-priority parser that explains its old syntax.
#[test]
fn a_parser_of_lower_priority_may_read_as_far() {
    let mut formatter = Formatter::new().unwrap();
    let source = "theorem t (a b : Nat) (h : a = b) (h' : b = a) : a = b := by\n  rwa [h] at h'\n";
    let rules = formatter.layout_rules(source).unwrap();
    assert!(rules.iter().all(|(proved, _)| *proved), "{rules:#?}");
    assert!(
        !rules
            .iter()
            .any(|(_, rule)| rule.contains("rwaAtLegacyLocation")),
        "{rules:#?}"
    );
    formatter.finish().unwrap();
}

/// A parser inside `atomic` may read past the parser that won and still
/// lose: its failure is taken back to where it started. In `(do … : T)` the
/// reassignment `pure w : T := …` is tried and fails at `)`.
#[test]
fn an_atomic_parser_may_fail_beyond_the_winner() {
    let mut formatter = Formatter::new().unwrap();
    let source = "def f (w : Nat) : Id Nat :=\n  (do\n    pure w : Id Nat)\n";
    let rules = formatter.layout_rules(source).unwrap();
    assert!(rules.iter().all(|(proved, _)| *proved), "{rules:#?}");
    formatter.finish().unwrap();
}

/// The account of the parser that the rules are derived from is held against
/// what Lean read, and a disagreement refuses the file. These are cases
/// where an earlier account disagreed.
#[test]
fn the_account_of_the_parser_agrees_with_what_lean_read() {
    let mut formatter = Formatter::new().unwrap();
    for source in [
        // The body of a declaration is a term of the lowest precedence,
        // which admits every operator, unless it starts with `by`.
        "def lt (a b : Nat) : Prop := a < b ∨ a = b\n",
        "theorem t (a : Nat) : a = a := by rfl\n",
        // Lean reads this both as a set and as a structure instance whose
        // fields are the indices `1` and `2`: the same digits are a number
        // to one parser and a field index to the other.
        "def set := {1, 2}\n",
        // A field index does not start with `0`, so this is a set only.
        "def zero := {0}\n",
    ] {
        let rules = formatter.layout_rules(source).unwrap();
        assert!(
            rules.iter().all(|(proved, _)| *proved),
            "{source}: {rules:#?}"
        );
    }
    formatter.finish().unwrap();
}

/// A rule marked necessary lets the cover check discard every layout that
/// breaks it, so Lean must read no such layout as the input. Each of these
/// layouts breaks a rule that was once marked necessary, and Lean reads it
/// as the input.
#[test]
fn a_rule_that_asks_for_more_than_lean_does_is_not_necessary() {
    let mut formatter = Formatter::new().unwrap();
    let carriage_return = "-- comment ending in a lone CR\r";
    for (source, layout) in [
        // A rule that keeps a parser Lean did not take from winning: the
        // application must not go on to read `}"`, which starts no argument
        // whatever precedes it.
        (
            "def f (x : Nat) : String := s!\"{x}\"\n",
            "def f (x : Nat) : String := s!\"{x }\"\n",
        ),
        (
            "def f (g : Nat → Nat) (x : Nat) : String := s!\"{g x}\"\n",
            "def f (g : Nat → Nat) (x : Nat) : String := s!\"{g x\n}\"\n",
        ),
        // A rule that keeps two items apart: a comment starts wherever a
        // token could, so it ends the number without a space.
        ("def x := 1 -- c\n", "def x := 1-- c\n"),
        // A rule that no layout meets, the input's included.
        (carriage_return, carriage_return),
    ] {
        assert!(
            formatter.reparses_identically(source, layout).unwrap(),
            "{layout}"
        );
        let report = formatter
            .fuzz_necessary_rules(layout, 1, 0, 0, false, &Default::default())
            .unwrap();
        assert!(report.failures.is_empty(), "{layout}: {report:#?}");
    }
    // What stays necessary is: one rule of every kind is broken in turn, and
    // Lean reads none of the layouts as the input.
    let source = "def f (g : Nat → Nat) (x : Nat) : IO Unit := do\n  \
        IO.println s!\"{g x}\" -- shown\n  pure ()\n";
    let report = formatter
        .fuzz_necessary_rules(source, 1, usize::MAX, 0, false, &Default::default())
        .unwrap();
    assert!(report.failures.is_empty(), "{report:#?}");
    for kind in &report.kinds {
        assert!(report.tried.contains(kind), "{kind}: {report:#?}");
    }
    for kind in [
        "Lean.Parser.Term.app: Ws",
        "Lean.Parser.Term.app: ColGt",
        "Lean.Parser.Term.doSeqIndent: ColGe",
        "tokens: line comment: Linebreak",
    ] {
        assert!(
            report.kinds.iter().any(|found| found == kind),
            "{kind}: {report:#?}"
        );
    }
    formatter.finish().unwrap();
}

/// The rules derived for a parsed module.
fn derived(module: &Module) -> crate::Result<Vec<crate::obligations::Clause>> {
    let mut tokens: Vec<_> = (0..module.items.len())
        .filter(|&index| module.items[index].kind == ItemKind::Token)
        .collect();
    tokens.push(module.items.len());
    let grammar = crate::grammar::Grammar::bundled().unwrap();
    crate::obligations::analyze(
        grammar,
        &module.tree,
        &tokens,
        &module.reading,
        &module.items,
        &crate::ext::Extensions::new(),
        &[],
    )
}

fn parsed(formatter: &mut Formatter, source: &str) -> Module {
    Module::from_parsed(source, formatter.frontend.parse(source).unwrap()).unwrap()
}

/// After `open … in`, Lean reads with the scoped syntax of the opened
/// namespaces in force, and the rules are derived with that grammar. The
/// notation `~` exists only there: for the next command it is not a token.
#[test]
fn the_syntax_after_open_in_has_its_own_grammar() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let source = "open List in\ntheorem t (l m : List Nat) (h : l ~ m) : m ~ l := h.symm\n\
        theorem u (a b : Nat) (h : a = b) : b = a := h.symm\n";
    let module = parsed(&mut formatter, source);
    let reading = &module.reading;
    let [zone] = reading.zones.as_slice() else {
        panic!("{:?}", reading.zones);
    };
    let notation = |grammar: usize| {
        let available = &reading.grammars[grammar];
        available.tokens.contains("~") && available.members["term"].contains("List.term_~_")
    };
    assert!(notation(zone.grammar) && !notation(reading.uses[0]) && !notation(reading.uses[1]));
    // The syntax after `in`: everything but `open List`.
    assert_eq!(zone.tokens.start, 2);
    let clauses = derived(&module).unwrap();
    assert!(
        clauses.iter().all(|clause| !clause.atoms.is_empty()),
        "{clauses:#?}"
    );
    // A module whose `open … in` brings nothing new is formatted as before.
    let plain = "open Nat in\ntheorem v (a b : Nat) (h : a = b) : b = a := h.symm\n";
    assert_eq!(formatter.format(plain).unwrap(), plain);
    formatter.finish().unwrap();
}

/// Scoped syntax is in force inside its namespace and where that is opened,
/// and goes when the scope ends. The frontend works a grammar out once for
/// each state of Lean's parser and takes it up again where the state comes
/// back: after the `end` of a scope, and in a namespace entered again.
#[test]
fn scoped_syntax_comes_and_goes_with_its_scope() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let uses_it = "(l m : List Nat) (h : l ~ m) : m ~ l := h.symm\n";
    // Each command, and whether `~` is in force where Lean starts to read
    // it. A command that opens a scope is read outside it, and the one that
    // ends it inside.
    let commands = [
        ("theorem a : True := trivial\n".to_owned(), false),
        ("namespace List\n".to_owned(), false),
        (format!("theorem b {uses_it}"), true),
        ("end List\n".to_owned(), true),
        ("theorem c : True := trivial\n".to_owned(), false),
        ("section\n".to_owned(), false),
        ("open List\n".to_owned(), false),
        (format!("theorem d {uses_it}"), true),
        ("end\n".to_owned(), true),
        ("namespace Canolean\n".to_owned(), false),
        ("theorem e : True := trivial\n".to_owned(), false),
        ("end Canolean\n".to_owned(), false),
        ("namespace List\n".to_owned(), false),
        (format!("theorem f {uses_it}"), true),
        ("end List\n".to_owned(), true),
    ];
    let source: String = commands
        .iter()
        .map(|(command, _)| command.as_str())
        .collect();
    let module = parsed(&mut formatter, &source);
    let reading = &module.reading;
    let notation = |grammar: usize| {
        let available = &reading.grammars[grammar];
        available.tokens.contains("~") && available.members["term"].contains("List.term_~_")
    };
    let (without, with) = (reading.uses[0], reading.uses[2]);
    assert!(!notation(without) && notation(with));
    // The end of the file is read as a command too, outside every scope.
    let expected: Vec<usize> = commands
        .iter()
        .map(|(_, scoped)| if *scoped { with } else { without })
        .chain([without])
        .collect();
    assert_eq!(reading.uses, expected);
    let clauses = derived(&module).unwrap();
    assert!(
        clauses.iter().all(|clause| !clause.atoms.is_empty()),
        "{clauses:#?}"
    );
    formatter.finish().unwrap();
}

/// Syntax that the grammar data does not describe could read anything under
/// another layout. A module read with such syntax in force gets no rules,
/// whether or not it uses the syntax.
#[test]
fn syntax_in_force_without_a_skeleton_is_refused() {
    let mut formatter = Formatter::new().unwrap();
    let mut module = parsed(&mut formatter, "def f := 1\n");
    assert!(derived(&module).is_ok());
    let grammar = module.reading.uses[0];
    module.reading.grammars[grammar]
        .members
        .entry("term".to_owned())
        .or_default()
        .insert("Project.notation".to_owned());
    let error = derived(&module).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("the term syntax Project.notation is in force"),
        "{error}"
    );
    formatter.finish().unwrap();
}

/// Lean lets parsers of every kind read an antiquotation, in ways the
/// grammar data leaves out. The rules keep those ways closed.
#[test]
fn antiquotations_are_read_as_in_the_input() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let ws = |atom: &crate::layout_core::Atom| {
        atom.guard == crate::layout_core::Guard::Ws && atom.expect
    };
    // `g $x` applies `g` to an antiquotation. The `$` of `g $ x` starts
    // none, and keeps whitespace after it.
    let module = parsed(&mut formatter, "def f (g : Nat → Nat) (x : Nat) := g $ x\n");
    let dollar = module
        .items
        .iter()
        .position(|item| item.text == "$")
        .unwrap();
    let clauses = derived(&module).unwrap();
    let followed = clauses.iter().any(|clause| {
        clause.origin.starts_with("antiquotation")
            && matches!(clause.atoms.as_slice(), [atom] if ws(atom) && atom.token == dollar + 1)
    });
    assert!(followed, "{clauses:#?}");
    // After a symbol, `%$n` names the symbol's syntax: `)% $n` is not `) % $n`.
    let module = parsed(
        &mut formatter,
        "import Lean\nopen Lean\ndef f (a n : Term) : MacroM Term := `(g ($a) % $n)\n",
    );
    let percent = module
        .items
        .iter()
        .position(|item| item.text == "%")
        .unwrap();
    let clauses = derived(&module).unwrap();
    let kept_apart = clauses.iter().any(|clause| {
        clause.origin.starts_with("antiquotation")
            && matches!(clause.atoms.as_slice(), [atom] if ws(atom) && atom.token == percent)
    });
    assert!(kept_apart, "{clauses:#?}");
    // A parser that loses may read an antiquotation again under another
    // saved position: `let … := … | …` saves that of `let`. What Lean does
    // at the `$` is known for a category parser, and followed.
    let source = "import Lean\nopen Lean\n\
        def f (error : String) (states : Array Nat) : IO Json := do\n  \
        let failure := json% {status: \"failed\", error: $error, state: $(states.size - 1)}\n  \
        return failure\n";
    let rules = formatter.layout_rules(source).unwrap();
    assert!(rules.iter().all(|(proved, _)| *proved), "{rules:#?}");
    for layout in formatter.candidate_layouts(source, 5, 8).unwrap() {
        assert!(
            formatter.reparses_identically(source, &layout).unwrap(),
            "{layout}"
        );
    }
    formatter.finish().unwrap();
}

/// What Lean reads can depend on an option. With `doc.verso` set, a
/// documentation comment is markup, read relative to the column where the
/// comment opens, and not one token whatever the layout. The option reaches
/// the parser from a `set_option` command, or for the syntax after
/// `set_option … in`, which may be a term. No rules are derived for such a
/// comment.
#[test]
fn a_documentation_comment_read_as_markup_is_refused() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let plain = "def f : Nat :=\n  let rec /-- A *doc*. -/ g : Nat := 1\n  g\n";
    assert!(
        formatter
            .written_layout_rules(plain)
            .unwrap()
            .iter()
            .all(|(met, _)| *met)
    );
    for source in [
        "set_option doc.verso true\n/-- A *doc*. -/\ndef f := 1\n",
        "set_option doc.verso true in\n/-- A *doc*. -/\ndef f := 1\n",
        "def f : Nat :=\n  set_option doc.verso true in\n  let rec /-- A *doc*. -/ g : Nat := 1\n  g\n",
    ] {
        let error = formatter.written_layout_rules(source).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Unsupported, "{source}: {error}");
        assert!(
            error.to_string().contains("versoCommentBody"),
            "{source}: {error}"
        );
        assert_eq!(
            formatter.format(source).unwrap_err().kind,
            ErrorKind::Unsupported,
            "{source}"
        );
    }
    // The option ends with its section, and other options change nothing.
    for source in [
        "section\n\nset_option doc.verso true\n\nend\n\n/-- A *doc*. -/\ndef f := 1\n",
        "set_option maxRecDepth 2048\n\nset_option trace.Meta.debug \"x\" in\n/-- A *doc*. -/\ndef f := 1\n",
    ] {
        assert_eq!(formatter.format(source).unwrap(), source);
    }
    formatter.finish().unwrap();
}

/// Lean reads the longest entry of its token table that the text starts
/// with. Inside `namespace Int`, `+1]` is one, for the notation `-[n+1]`.
/// So a `+` is still read as itself before `1`, unless a `]` follows the
/// `1` directly as well: one of the two gaps must keep its whitespace.
#[test]
fn a_longer_token_is_read_only_where_all_of_it_is_adjacent() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let layout = |index: &str| {
        format!(
            "namespace Int\n\ntheorem t (n : Nat) (xs : Array Nat) (h : n+1 < xs.size) : xs[{index}] = xs[n + 1] := rfl\n\nend Int\n"
        )
    };
    let source = layout("n + 1");
    let rules = formatter.written_layout_rules(&source).unwrap();
    assert!(rules.iter().all(|(met, _)| *met), "{rules:#?}");
    let across = rules
        .iter()
        .filter(|(_, rule)| rule.contains("`+` and the 2 items after it"))
        .count();
    let pair = rules
        .iter()
        .filter(|(_, rule)| rule.contains("`+` and `1` are read differently"))
        .count();
    assert_eq!((across, pair), (2, 0), "{rules:#?}");
    for (index, same) in [
        ("n+ 1", true),
        ("n+1 ", true),
        ("n +1", false),
        ("n+1", false),
    ] {
        assert_eq!(
            formatter
                .reparses_identically(&source, &layout(index))
                .unwrap(),
            same,
            "{index}"
        );
    }
    for seed in [1, 2, 3] {
        let report = formatter.fuzz_written_layout(&source, seed, 300).unwrap();
        assert!(
            report.failures.is_empty() && report.layouts != 0,
            "{:#?}",
            report.failures
        );
    }
    formatter.finish().unwrap();
}

/// `r"…"` is a raw string literal, so an identifier `r` keeps whitespace
/// before a string. Between the binders of `fun` the grammar asks for none.
#[test]
fn an_identifier_is_not_joined_to_a_string_that_makes_it_a_literal() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let source = "def f : Nat → String → Nat := fun r \"x\" => r\n";
    let rules = formatter.written_layout_rules(source).unwrap();
    assert!(rules.iter().all(|(met, _)| *met), "{rules:#?}");
    let apart = rules
        .iter()
        .any(|(_, rule)| rule.contains("`r` and `\"x\"` are read differently when joined"));
    assert!(apart, "{rules:#?}");
    assert!(
        !formatter
            .reparses_identically(source, &source.replace("r \"x\"", "r\"x\""))
            .unwrap()
    );
    // A keyword that ends in a symbol is read the same before an identifier.
    let source = "def g (x : Nat) : Nat := binop% HAdd.hAdd x x\n";
    let rules = formatter.written_layout_rules(source).unwrap();
    assert!(rules.iter().all(|(met, _)| *met), "{rules:#?}");
    assert!(
        !rules.iter().any(|(_, rule)| rule.contains("`binop%` and")),
        "{rules:#?}"
    );
    assert!(
        formatter
            .reparses_identically(source, &source.replace("binop% HAdd", "binop%HAdd"))
            .unwrap()
    );
    for (source, seed) in [
        (source, 1),
        (source, 2),
        ("def f : Nat → String → Nat := fun r \"x\" => r\n", 3),
    ] {
        let report = formatter.fuzz_written_layout(source, seed, 200).unwrap();
        assert!(
            report.failures.is_empty() && report.layouts != 0,
            "{:#?}",
            report.failures
        );
    }
    formatter.finish().unwrap();
}

/// `rawIdent` reads an identifier from the text itself, without the token
/// table, so a keyword is an identifier to it. After the `.` that stands for
/// an argument, `then` is the keyword of the `if`. Without the space, `.then`
/// is a dotted identifier, and the `if` has no `then`.
#[test]
fn a_keyword_is_an_identifier_to_a_parser_of_raw_text() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let source = "def f (xs : List (Option Nat)) : List Nat :=\n  xs.map (if let some x := . then x else 0)\n";
    let rules = formatter.written_layout_rules(source).unwrap();
    assert!(rules.iter().all(|(met, _)| *met), "{rules:#?}");
    let apart = rules.iter().any(|(_, rule)| {
        rule.contains("dotIdent") && rule.contains("not NoWs between `.` and `then`")
    });
    assert!(apart, "{rules:#?}");
    assert!(
        !formatter
            .reparses_identically(source, &source.replace(". then", ".then"))
            .unwrap()
    );
    for seed in 1..=6 {
        let report = formatter.fuzz_written_layout(source, seed, 300).unwrap();
        assert!(
            report.failures.is_empty() && report.layouts != 0,
            "{:#?}",
            report.failures
        );
    }
    formatter.finish().unwrap();
}

/// A parser that loses may read on past what the winner read. Here
/// `let … := … | …` loses to `let … := …`, having read the value again
/// under a position of its own, that of `let`, where the winner had that of
/// the block's first statement. The `←` in the value starts a statement,
/// which `x := …` could be, so a term is read with no end in sight. The
/// block in it ended, for the winner, at a guard that failed before the
/// next statement. The guard fails for the parser followed too, in every
/// layout the rules allow, and its block ends at the same place. Were that
/// not known, each token after the block could go on the block or be one
/// more argument, with nothing to tell which: 2⁹⁰ ways here.
#[test]
fn a_parser_that_lost_is_followed_through_a_long_block() {
    let mut formatter = Formatter::new().unwrap();
    let mut source = String::from(
        "def f (g : Nat → Nat → Nat) (xs : List Nat) : IO Nat := do\n  IO.println (g 0 0)\n  let ys := id <| ← xs.mapM fun x => do\n    pure x\n",
    );
    for index in 0..30 {
        source.push_str(&format!("  IO.println (g {index} 1)\n"));
    }
    source.push_str("  pure ys.length\n");
    let rules = formatter.written_layout_rules(&source).unwrap();
    assert!(
        rules.iter().all(|(met, _)| *met),
        "{:#?}",
        rules.iter().filter(|(met, _)| !met).collect::<Vec<_>>()
    );
    formatter.finish().unwrap();
}

/// A command may hold any number of items: the alternatives of a `match`,
/// the elements of an array, the statements of a `do` block, the fields of
/// a structure. The derivation goes through a repetition in a loop. When it
/// went one call deeper at each item, a few hundred of them overflowed the
/// stack.
#[test]
fn a_long_repetition_does_not_deepen_the_derivation() {
    let mut formatter = Formatter::with_context(true).unwrap();
    let items = 0..400;
    let alternatives: String = items
        .clone()
        .map(|index| format!("  | {index} => {index}\n"))
        .collect();
    let elements: Vec<String> = items.clone().map(|index| index.to_string()).collect();
    let statements: String = items
        .clone()
        .map(|index| format!("  IO.println \"{index}\"\n"))
        .collect();
    let fields: String = items.map(|index| format!("  f{index} : Nat\n")).collect();
    let source = format!(
        "def f (n : Nat) : Nat :=\n  match n with\n{alternatives}  | _ => 0\n\n\
         def a : Array Nat := #[{}]\n\n\
         def g : IO Unit := do\n{statements}\n\
         structure S where\n{fields}",
        elements.join(", ")
    );
    let output = formatter.format(&source).unwrap();
    for part in [&alternatives, &statements, &fields] {
        assert!(output.contains(part.as_str()));
    }
    assert_eq!(formatter.format(&output).unwrap(), output);
    formatter.finish().unwrap();
}

/// The assumption the formatter rests on, tested against the real parser on
/// sources kept in this repository: when separators are changed at random
/// wherever the layout rules allow, Lean still reads the input's syntax.
/// `tests/layout_rules.rs` does the same on a larger corpus.
#[test]
fn lean_reads_mutated_layouts_the_rules_allow() {
    let sources = [
        include_str!("../Canolean/CanonicalLeanSource.lean"),
        include_str!("../examples/Imported.lean"),
        concat!(
            "def f (c : Bool) (xs : Array Nat) : IO Nat := do\n",
            "  let mut total := 0\n",
            "  for x in xs do\n",
            "    if c then\n",
            "      total := total + x\n",
            "    else if x > 3 then\n",
            "      total := total + 1\n",
            "    else\n",
            "      pure ()\n",
            "  let y ← if c then pure 1 else pure 2\n",
            "  return total + y\n",
        ),
        concat!(
            "theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n",
            "  constructor\n",
            "  · exact hp\n",
            "  · first\n",
            "    | exact hq\n",
            "    | assumption\n",
            "def g : Nat → Nat\n",
            "  | 0 => 1\n",
            "  | n + 1 =>\n",
            "    match n with\n",
            "    | 0 => 2\n",
            "    | _ => g n\n",
            "structure Point where\n",
            "  x : Nat\n",
            "  y : Nat := 0\n",
            "def origin : Point := { x := 0 }\n",
            "def shifted (p : Point) : Point := { p with x := p.x + 1, y := p.y }\n",
            "theorem chain (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := calc\n",
            "  a = b := h₁\n",
            "  _ = c := h₂\n",
            "def pair : Nat × Nat := ⟨1, 2⟩\n",
            "def total (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + x) 0 -- a comment\n",
            "/- A block comment between declarations. -/\n",
            "def h (n : Nat) : Nat :=\n",
            "  let m := n + 1\n",
            "  m * helper\n",
            "where\n",
            "  helper : Nat := 1\n",
        ),
    ];
    let mut formatter = Formatter::new().unwrap();
    let (mut kept, mut refused, mut layouts) = (0, 0, 0);
    for source in sources {
        for seed in 1..=3 {
            let report = formatter
                .fuzz_layout_rules(source, seed, 400, false)
                .unwrap();
            assert!(
                report.failures.is_empty(),
                "seed {seed}: {}",
                report.failures.join("\n")
            );
            kept += report.kept;
            refused += report.refused;
            layouts += report.layouts;
        }
    }
    // The rules must both allow and refuse changes for this to test them.
    assert!(
        kept > 500 && refused > 100,
        "{kept} kept, {refused} refused, {layouts} layouts"
    );
    formatter.finish().unwrap();
}

#[test]
fn bundled_attributes_and_term_notations_use_grammar_driven_roles() {
    let source = concat!(
        "@[ grind = , specialize  1 , deprecated  foo \"old\" +typeChanged ( since := \"2026-01-01\" ) ]\n",
        "def f (a : Array Nat) (n : Nat) (b c : Bool) : Nat :=\n",
        "  let x := (Nat.succ∘Nat.succ) n\n",
        "  let y := bif b^^c then x else 0\n",
        "  let s := a[0 : 1]\n",
        "  let v := #v[ 1 , 2 ]\n",
        "  let bv := 5#8\n",
        "  y + s.size + v.size + bv.toNat\n\n",
        "@[ instance  high , cbv_eval ← ]\n",
        "def inst : Inhabited Nat := ⟨0⟩\n\n",
        "attribute [ -simp ] f\n\n",
        "def dep (xs : List Nat) : Prop := ∀ x ∈ xs, x ∣ 2\n\n",
        "def sigmaPair : (x : Nat) × Fin (x + 1) := ⟨0, ⟨0, Nat.zero_lt_one⟩⟩\n\n",
        "def lift (n : Nat) : Int := ↑n\n",
    );
    let expected = concat!(
        "@[grind =, specialize 1, deprecated foo \"old\" +typeChanged (since := \"2026-01-01\")]\n",
        "def f (a : Array Nat) (n : Nat) (b c : Bool) : Nat :=\n",
        "  let x := (Nat.succ ∘ Nat.succ) n\n",
        "  let y := bif b ^^ c then x else 0\n",
        "  let s := a[0 : 1]\n",
        "  let v := #v[1, 2]\n",
        "  let bv := 5#8\n",
        "  y + s.size + v.size + bv.toNat\n\n",
        "@[instance high, cbv_eval ←]\n",
        "def inst : Inhabited Nat := ⟨0⟩\n\n",
        "attribute [-simp] f\n\n",
        "def dep (xs : List Nat) : Prop := ∀ x ∈ xs, x ∣ 2\n\n",
        "def sigmaPair : (x : Nat) × Fin (x + 1) := ⟨0, ⟨0, Nat.zero_lt_one⟩⟩\n\n",
        "def lift (n : Nat) : Int := ↑n\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(output, expected);
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn builtin_terms_tactics_and_member_modifiers_format_canonically() {
    let source = concat!(
        "structure Box where\n",
        "  private mk ::\n",
        "  /-- The stored value. -/\n",
        "  private value : Nat\n",
        "  (ok : value = value := by rfl)\n\n",
        "local instance (priority := high) : Inhabited Box :=\n",
        "  ⟨Box.mk 0 rfl⟩\n\n",
        "def unwrap (b : Box) : Nat :=\n",
        "  have h : b.value = b.value := rfl\n",
        "  let rec go (n : Nat) : Nat := n\n",
        "  go b.value\n\n",
        "def coerce : Decidable (0 = 0) := inferInstanceAs <| Decidable (0 = 0)\n\n",
        "def fail : Nat := panic! \"boom\"\n\n",
        "def ret : Id Nat := do\n",
        "  return 1\n\n",
        "theorem ext_demo (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by\n",
        "  ext x\n",
        "  exact h x\n\n",
        "theorem intros_demo : ∀ a b : Nat, a = a := by\n",
        "  intros a _\n",
        "  rfl\n",
    );
    let mut formatter = Formatter::new().unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    assert!(output.contains("  private mk ::\n"));
    assert!(output.contains("  private value : Nat\n"));
    assert!(output.contains("  (ok : value = value := by\n    rfl)\n"));
    assert!(output.contains("local instance (priority := high) : Inhabited Box :="));
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn grind_pattern_add_decl_doc_and_scoped_in_commands_format_canonically() {
    let source = concat!(
        "def helper (n : Nat) : Nat := n\n\n",
        "/-- Documentation attached separately. -/\n",
        "add_decl_doc helper\n\n",
        "theorem helper_eq (n : Nat) : helper n = n := rfl\n\n",
        "grind_pattern helper_eq => helper n where\n",
        "  n =/= 0\n",
        "  is_ground n\n\n",
        "variable (α : Type) in\n",
        "attribute [simp] helper_eq in\n",
        "def keep (x : α) : α := x\n",
    );
    let expected = concat!(
        "def helper (n : Nat) : Nat := n\n\n",
        "/-- Documentation attached separately. -/\n",
        "add_decl_doc helper\n\n",
        "theorem helper_eq (n : Nat) : helper n = n := rfl\n\n",
        "grind_pattern helper_eq => helper n\n",
        "where\n",
        "  n =/= 0\n",
        "  is_ground n\n\n",
        "variable (α : Type) in\n",
        "attribute [simp] helper_eq in\n",
        "def keep (x : α) : α := x\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(output, expected);
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn grammar_driven_tactics_do_elems_where_helpers_and_records_format_canonically() {
    let source = concat!(
        "structure Pair where\n",
        "  a : Nat\n",
        "  b : Nat\n\n",
        "def firstOnly (p : Pair) : Nat :=\n",
        "  let { a, .. } := p\n",
        "  helper1 a + helper2 a\n",
        "where\n",
        "  helper1 (n : Nat) : Nat := n + 1\n",
        "  helper2 (n : Nat) : Nat := n + 2\n\n",
        "theorem ind_pre_tactic (n : Nat) : n + 0 = n := by\n",
        "  induction n with simp\n",
        "  | succ n ih => exact ih\n\n",
        "theorem intro_tuple : ∀ p : Nat × Nat, p.1 = p.1 := by\n",
        "  intro (a, b)\n",
        "  rfl\n\n",
        "def double (n : Nat) : Nat := n + n\n\n",
        "theorem conv_unfold (n : Nat) : double n = n + n := by\n",
        "  conv => lhs; unfold double\n",
        "  rfl\n\n",
        "theorem grind_params (n : Nat) : double n = n + n := by\n",
        "  grind [double]\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn ascii_cdot_match_params_bracketed_tactic_trailing_sep_and_multi_let_cover() {
    let source = concat!(
        "theorem ascii_dots (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n",
        "  constructor\n",
        "  . exact hp\n",
        "  . exact hq\n\n",
        "theorem bracketed_tactic_block (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n",
        "  constructor\n",
        "  { exact hp }\n",
        "  { exact hq }\n\n",
        "def match_generalizing_and_motive (n : Nat) : Nat :=\n",
        "  match (generalizing := false) (motive := fun _ => Nat) n with\n",
        "  | 0 => 0\n",
        "  | k + 1 => k\n\n",
        "theorem indented_termination_by (n : Nat) : n = n := by\n",
        "  cases n with\n",
        "  | zero => rfl\n",
        "  | succ k => exact congrArg Nat.succ (indented_termination_by k)\n",
        "  termination_by n\n\n",
        "structure Box where\n",
        "  val : Nat\n\n",
        "instance : ToString Box where\n",
        "  toString b := pad b.val\n",
        "  where\n",
        "    pad n := toString n\n\n",
        "def chained_semicolon_lets (aaaaaaaaaa bbbbbbbbbb cccccccccc dddddddddd eeeeeeeeee ffffffffff : Nat) : Nat :=\n",
        "  let a : Nat := aaaaaaaaaa;\n",
        "  let b : Nat := bbbbbbbbbb + cccccccccc + dddddddddd + eeeeeeeeee + ffffffffff;\n",
        "  a + b\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn mvcgen_invariants_bullets_break_without_term_app_capture() {
    let source = concat!(
        "import Std.Tactic.Do\n\n",
        "theorem mvcgen_demo : True := by\n",
        "  mvcgen invariants\n",
        "  · (fun x : Nat => x + 1)\n",
        "  · by exact True.intro\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn init_and_lake_syntax_fixes_format_canonically() {
    let source = concat!(
        "module\n",
        "prelude\n",
        "public import Init\n\n",
        "public section\n\n",
        "structure Config where\n",
        "  val : Nat\n",
        "  deriving @[expose] BEq\n\n",
        "@[grind .]\n",
        "def ascii_cdot_and_pattern (n : Nat) : Nat :=\n",
        "  let f : Nat → Nat := (. + 1)\n",
        "  match n with\n",
        "  | 0 => 0\n",
        "  | d@hd:(d' + 1) => f (d + d')\n\n",
        "theorem binder_pred_ne (k : Nat) : ∃ i ≠ k, i = k + 1 := by\n",
        "  refine ⟨k + 1, ?_, rfl⟩\n",
        "  omega\n\n",
        "theorem suffices_and_by_body (p : Prop) (hp : p) : p :=\n",
        "  suffices p by assumption\n",
        "  by exact hp\n\n",
        "theorem eq_rhs_have_block (n : Nat) : n = haveI : n = n := by rfl\n",
        "    n := rfl\n\n",
        "def record_trailing_sep (c : Config) : Config :=\n",
        "  { c with\n",
        "    val := c.val + 1\n",
        "    }\n\n",
        "def if_do_without_else (b c : Bool) : Id Unit :=\n",
        "  if b then\n",
        "    do\n",
        "      if c then\n",
        "        pure ()\n",
        "  else\n",
        "    pure ()\n\n",
        "seal ascii_cdot_and_pattern\n",
        "unseal ascii_cdot_and_pattern\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn block_bindings_and_do_rhs_avoid_illegal_wraps() {
    let source = concat!(
        "class abbrev MyEq (α : Type) := BEq α\n\n",
        "def term_return_app (f : Nat → Nat → Nat) (a b : Nat) : Id Nat :=\n",
        "  return f a b\n\n",
        "def paren_let_ascription (x : Nat) : Nat :=\n",
        "  (letI : Inhabited Nat := ⟨x⟩; Nat.add x x : Nat)\n\n",
        "def record_let_field (x : Nat) : Prod Nat Nat where\n",
        "  fst := let y := Nat.add x 1; y\n",
        "  snd := x\n\n",
        "def do_let_if_and_nested_action (b : Bool) (x : Nat) : Id Nat := do\n",
        "  let v ← if b then pure (Nat.add x 1) else pure x\n",
        "  let w ← pure (← if b then pure v else pure x)\n",
        "  return w\n\n",
        "def if_by_else (b : Bool) : True :=\n",
        "  if b then by simp else True.intro\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn in_file_mixfix_and_notation_commands_format_canonically() {
    let source = concat!(
        "namespace Demo\n\n",
        "/-- Custom equivalence. -/\n",
        "@[inherit_doc] scoped infixl:50 \" ~d \" => Eq\n",
        "recommended_spelling \"demoEq\" for \"~d\" in [Eq, «term_~d_»]\n\n",
        "theorem eq_demo (a b : Nat) (h : a ~d b) : a ~d b := h\n\n",
        "section\n",
        "local notation \"MyNat\" => Nat\n",
        "def use_local (x : MyNat) : MyNat :=\n",
        "  assert! x == x\n",
        "  x + 1\n",
        "end\n\n",
        "end Demo\n\n",
        "open Demo in\n",
        "theorem open_demo (a b : Nat) (h : a ~d b) : a ~d b := h\n",
    );
    let mut formatter = Formatter::new().unwrap();
    let output = formatter.format(source).unwrap();
    assert!(
        output.contains("/-- Custom equivalence. -/\n@[inherit_doc] scoped infixl:50"),
        "{output}"
    );
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);

    // Ensure in-file notation does not leak into a subsequent file sharing the same Formatter.
    let next = "def plain (MyNat : Nat) : Nat := MyNat + 1\n";
    assert_eq!(formatter.format(next).unwrap(), next);
    formatter.finish().unwrap();
}

#[test]
fn verso_extension_formats_and_verifies_verso_docs() {
    use crate::ext::{Extensions, VersoExtension};

    let supported = concat!(
        "set_option doc.verso true\n\n",
        "/-! # Overview\n\nA module doc with an opening-line header and col-0 body.\n-/\n\n",
        "/-- Single-line *Verso* doc. -/\n",
        "structure Pair where\n",
        "  /-- Single-line indented *Verso* field doc. -/\n",
        "  fst : Nat\n",
        "  snd : Nat\n\n",
        "/--\nMulti-line Verso doc with blank opening line:\n- item one\n- item two\n-/\n",
        "def Pair.sum (p : Pair) : Nat := p.fst + p.snd\n\n",
        "/-- Multi-line paragraph starting on the opening line\nand continuing at column 0.\n-/\n",
        "def Pair.zero : Pair := { fst := 0, snd := 0 }\n\n",
        "docs_to_verso Pair.sum, Pair.zero\n",
    );

    // Without the extension, Verso comments remain refused.
    let mut base = Formatter::with_context(true).unwrap();
    let err = base.format(supported).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");
    base.finish().unwrap();

    // Default VersoExtension (Lean-backed formatting + re-indentation + exact-AST verification).
    let mut verso = Formatter::with_context(true)
        .unwrap()
        .with_extensions(Extensions::new().with(VersoExtension::new()));
    let output = verso.format(supported).unwrap();
    assert_eq!(verso.format(&output).unwrap(), output);
    assert!(verso.reparses_identically(supported, &output).unwrap());
    let report = verso.fuzz_layout_rules(supported, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);

    // Multi-line indented Verso doc comments (even mis-indented in the input)
    // are formatted, re-indented to column 2, pinned, and fuzz-verified.
    let indented = concat!(
        "set_option doc.verso true\n\n",
        "structure Box where\n",
        "    /--\n",
        "    First paragraph.\n\n",
        "    Second paragraph.\n",
        "    -/\n",
        "    val : Nat\n",
        "    /--\n",
        "    List with star markers:\n",
        "    * one\n",
        "    * two\n",
        "    -/\n",
        "    tag : Nat\n",
        "    /--\n",
        "    List with dash markers:\n",
        "    - one\n",
        "    - two\n",
        "    -/\n",
        "    extra : Nat\n",
    );
    let indented_out = verso.format(indented).unwrap();
    assert!(
        indented_out
            .contains("  /--\n  First paragraph.\n\n  Second paragraph.\n  -/\n  val : Nat\n"),
        "{indented_out}"
    );
    assert!(
        indented_out
            .contains("  /--\n  List with star markers:\n  * one\n  * two\n  -/\n  tag : Nat\n"),
        "{indented_out}"
    );
    assert!(
        indented_out
            .contains("  /--\n  List with dash markers:\n  - one\n  - two\n  -/\n  extra : Nat\n"),
        "{indented_out}"
    );
    assert_eq!(verso.format(&indented_out).unwrap(), indented_out);
    assert!(verso.reparses_identically(indented, &indented_out).unwrap());
    let report = verso.fuzz_layout_rules(indented, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);

    // Valid opening-line fenced code block is canonicalized via Lean's Verso formatter.
    let fenced = concat!(
        "set_option doc.verso true\n\n",
        "/-- ```\n    code\n    ```\n-/\n",
        "def f : Nat := 1\n",
    );
    let fenced_out = verso.format(fenced).unwrap();
    assert_eq!(verso.format(&fenced_out).unwrap(), fenced_out);
    assert!(verso.reparses_identically(fenced, &fenced_out).unwrap());
    let report = verso.fuzz_layout_rules(fenced, 1, 300, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);

    // A Verso comment containing a Verso parse failure is refused fail-closed.
    let invalid = concat!(
        "set_option doc.verso true\n\n",
        "/-- ```\ncode\n```\n-/\n",
        "def bad : Nat := 1\n",
    );
    let err = verso.format(invalid).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");
    assert!(err.to_string().contains("parse failure"), "{err}");
    verso.finish().unwrap();

    // Verbatim-only mode still refuses column-sensitive multi-line comments.
    let mut verbatim = Formatter::with_context(true)
        .unwrap()
        .with_extensions(Extensions::new().with(VersoExtension::verbatim()));
    assert!(verbatim.format(supported).is_ok());
    let err = verbatim.format(indented).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");
    assert!(err.to_string().contains("column-sensitive"), "{err}");
    let err = verbatim.format(fenced).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");
    assert!(err.to_string().contains("column-sensitive"), "{err}");
    verbatim.finish().unwrap();
}

#[test]
fn non_builtin_keyword_command_after_imports_terminates_module_header() {
    let source = concat!(
        "import Init.Grind.Annotated\n\n",
        "grind_annotated \"2025-01-24\"\n\n",
        "def x := 1\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert_eq!(output, source);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 200, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);
    formatter.finish().unwrap();
}

#[test]
fn in_file_syntax_abbrev_and_declare_syntax_cat_format_canonically() {
    let source = concat!(
        "import Init.Tactics\n\n",
        "namespace Lean.Grind\n",
        "open Parser Tactic\n\n",
        "declare_syntax_cat myAtom (behavior := both)\n\n",
        "syntax myTag := &\"tag\" ident ?\n\n",
        "syntax (name := myAtomTag) myTag (\" : \" term)? : myAtom\n",
        "syntax (name := myAtomList) \"[\" ident,* \"]\" : myAtom\n\n",
        "scoped syntax (name := myUse) \"use_my_atom\" myAtom : term\n",
        "syntax (name := myLint) \"#my_lint\" (ppSpace configItem)* : command\n\n",
        "def sample : Nat := use_my_atom tag foo : 1\n\n",
        "end Lean.Grind\n",
    );
    let mut formatter = Formatter::with_context(true).unwrap();
    let output = formatter.format(source).unwrap();
    assert!(
        output.contains("syntax myTag := &\"tag\" ident ?\n"),
        "{output}"
    );
    assert!(
        output.contains("syntax (name := myAtomTag) myTag (\" : \" term)? : myAtom\n"),
        "{output}"
    );
    assert!(
        output.contains("syntax (name := myAtomList) \"[\" ident,* \"]\" : myAtom\n"),
        "{output}"
    );
    assert_eq!(formatter.format(&output).unwrap(), output);
    assert!(formatter.reparses_identically(source, &output).unwrap());
    let report = formatter.fuzz_layout_rules(source, 1, 200, false).unwrap();
    assert!(report.failures.is_empty(), "{:#?}", report.failures);

    // Defining custom command syntax is admitted, but invoking a newly defined
    // command in the same file stays refused fail-closed.
    let invoked = concat!(
        "syntax (name := customCmd) \"custom_cmd\" : command\n\n",
        "custom_cmd\n",
    );
    let err = formatter.format(invoked).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");

    // In-file syntax categories and rules must not leak into subsequent files.
    let next = "def clean (myTag : Nat) : Nat := myTag + 1\n";
    assert_eq!(formatter.format(next).unwrap(), next);
    formatter.finish().unwrap();
}
