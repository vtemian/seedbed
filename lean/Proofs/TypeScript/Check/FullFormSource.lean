import Proofs.TypeScript.Check.FullChoiceDynamicNameBody
import Proofs.TypeScript.Check.FullOperandScan
import Proofs.TypeScript.Check.FullPattern
import Proofs.TypeScript.Parser.FullCheckFind
import Proofs.TypeScript.Parser.FullKeyEqual
import Proofs.TypeScript.Lexical.LineBreak
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.form_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

private theorem prefix_eq (t : Tag) : «prefix» t = ok (t.view == .prefixUnaryExpression) := by
  cases t <;> rfl

private theorem bigint_eq (t : Tag) : bigint t = ok (t.view == .bigIntLiteral) := by
  cases t <;> rfl

private theorem grouped_eq (t : Tag) : grouped t = ok (t.view == .parenthesizedExpression) := by
  cases t <;> rfl

private theorem constant_eq (t : Tag) : constant t = ok t.view.constantOperand := by
  cases t <;> rfl

private theorem reference_eq (t : Tag) : reference t = ok (t.view == .typeReference) := by
  cases t <;> rfl

private theorem identifier_eq (t : Tag) : identifier t = ok (t.view == .identifier) := by
  cases t <;> rfl

private theorem decorator_eq (t : Tag) : decorator t = ok (t.view == .decorator) := by
  cases t <;> rfl

private theorem default_word_eq (t : Tag) : default_word t = ok (t.view == .defaultKeyword) := by
  cases t <;> rfl

private theorem minus_eq (k : Option token.TokenKind) :
    minus k = ok (k.map specTokenKind == some .minus) := by
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem closes_eq (k : token.TokenKind) :
    closes k = ok (specTokenKind k == .rightParen) := by
  cases k <;> rfl

private def negative (n : Full.Node) : Bool :=
  n.kind == .prefixUnaryExpression && (n.slotToken 0 == some .minus &&
    (n.atRole "operand").any (·.kind == .bigIntLiteral))

private theorem allowed_eq (n : Full.Node) : n.constantOperand =
    (n.kind.constantOperand || (n.signedNumber || negative n)) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try rfl
  cases fs with
  | token t _ rest =>
    cases rest with
    | child key final =>
      cases final
      cases t <;> try rfl
      · change (false || (key.kind == .numericLiteral)) =
          (false || ((key.kind == .numericLiteral) || false))
        cases key.kind == .numericLiteral <;> rfl
      · change (false || (key.kind == .numericLiteral || key.kind == .bigIntLiteral) ||
          key.kind == .numericLiteral) = (false || (key.kind == .numericLiteral ||
            key.kind == .bigIntLiteral))
        cases key.kind == .numericLiteral <;> cases key.kind == .bigIntLiteral <;> rfl

variable {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem negated_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {t : Tag} (tag : t.view = n.kind) :
    negated x h t ⦃ r => r = negative n ⦄ := by
  rw [negated, negative]
  simp only [prefix_eq, tag, Std.bind_ok]
  cases n.kind == .prefixUnaryExpression with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (dynamic_name.word_spec all node)
    intro got eq
    simp only [minus_eq, eq, Std.bind_ok]
    cases n.slotToken 0 == some .minus with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (roles.read_spec (key := 107#usize) (role := "operand") all node rfl)
      intro got found
      generalize n.atRole "operand" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some good =>
        simp only [bigint_eq, good.tag]
        exact (WP.spec_ok _).mpr rfl

theorem operand_allowed_loop_spec {src : Source} {h : Handle} {n : Full.Node}
    (all : Complete src x) (node : At src x h n) :
    operand_allowed_loop h x ⦃ r => r = n.withoutParens.constantOperand ⦄ := by
  rw [operand_allowed_loop.eq_def]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [grouped_eq, hdr.tag, Std.bind_ok]
  by_cases on : n.kind = .parenthesizedExpression
  · rw [beq_iff_eq.mpr on]
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
    intro inner rel
    obtain ⟨m, hm, eq, lt⟩ := Full.PatternCheck.parens n on
    rw [hm] at rel
    rw [eq]
    cases rel with
    | some child => exact operand_allowed_loop_spec all child
  · rw [beq_eq_false_iff_ne.mpr on, Full.PatternCheck.bare n on, allowed_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, constant_eq, hdr.tag, Std.bind_ok]
    cases n.kind.constantOperand with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      apply WP.spec_bind (dynamic_name.signed_spec all node hdr.tag)
      rintro _ rfl
      cases n.signedNumber with
      | true => exact (WP.spec_ok _).mpr rfl
      | false => exact negated_spec all node hdr.tag
termination_by sizeOf n
decreasing_by exact lt

theorem operand_allowed_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    operand_allowed x h ⦃ r => r = n.withoutParens.constantOperand ⦄ := by
  rw [operand_allowed]
  exact operand_allowed_loop_spec all node

theorem constant_type_spec {src : Slice U8} (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    constant_type src x h ⦃ r => r = Full.constantType (specSource src) n ⦄ := by
  rw [constant_type, Full.constantType]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [reference_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .typeReference with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (signatures.has_spec (key := 12#usize) (role := "typeArguments")
      all node rfl)
    rintro _ rfl
    cases n.hasRole "typeArguments" with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (roles.read_spec (key := 17#usize) (role := "typeName") all node rfl)
      intro got found
      generalize n.atRole "typeName" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | @some title v good =>
        simp only [identifier_eq, good.tag, Std.bind_ok, Option.any_some,
          Full.Node.identifierIs]
        cases v.kind == .identifier with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          rw [← good.span]
          let word := Array.to_slice (Array.make 5#usize [99#u8, 111#u8, 110#u8, 115#u8, 116#u8])
          have text : specSource word = Initial.ascii "const" := by rfl
          rw [← text]
          simp only [↓reduceIte, lift, Std.bind_ok]
          exact check_keys.spells_spec src title.span .Scalar word

private def spoken (x : SourceFile) (h : Handle) : Finder text.Span where
  run i := keyword_loop i x h
  test _ info := do
    let b ← decorator info.tag
    ok (!b)
  out info := info.span

private theorem spoken_unroll (x : SourceFile) (h : Handle) :
    (spoken x h).Unroll x h 0#usize := by
  intro i
  simp only [spoken, decorator_eq, Std.bind_ok]
  rw [keyword_loop]
  apply congrArg (Std.bind _)
  funext got
  cases got with
  | none => rfl
  | some entry =>
    apply congrArg (Std.bind _)
    funext found
    cases found with
    | none => rfl
    | some info =>
      simp only [decorator_eq, Std.bind_ok]
      cases info.tag.view == .decorator <;> rfl

theorem keyword_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (slot : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers") :
    keyword x h ⦃ r => r.map specSpan =
      ((n.childrenAt "modifiers").find? (·.kind != .decorator)).map Full.Node.span ⦄ := by
  rw [keyword]
  apply WP.spec_mono (Finder.spec (spoken x h) all node slot (spoken_unroll x h)
    (·.kind != .decorator) (by
      intro k v info _ good
      simp only [spoken, decorator_eq, good.tag, Std.bind_ok]
      exact (WP.spec_ok _).mpr rfl) 0#usize)
  rintro _ ⟨hit, rfl, seen⟩
  change roles.Viewed hit ((n.childrenAt "modifiers").find? _) at seen
  generalize (n.childrenAt "modifiers").find? _ = answer at seen ⊢
  cases seen with
  | none => rfl
  | some good => exact congrArg some good.span

theorem exported_loop_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (slot : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers") (i : Usize) :
    exported_loop i x h ⦃ b => b =
      ((n.childrenAt "modifiers").drop i.val).any (·.kind == .defaultKeyword) ⦄ := by
  rw [exported_loop]
  apply WP.spec_bind (roles.child_room_spec (k := 0#usize) (role := "modifiers")
    all node slot i)
  rintro r ⟨rel, room⟩
  generalize hs : (n.childrenAt "modifiers")[i.val]? = opt at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hs)]
    exact (WP.spec_ok _).mpr rfl
  | @some k v present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp hs
    have size := room k rfl
    rw [List.drop_eq_getElem_cons inside, eq, List.any_cons]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [default_word_eq, hdr.tag, Std.bind_ok]
    cases v.kind == .defaultKeyword with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      step as ⟨next, move⟩
      rw [← move]
      exact exported_loop_spec all node slot next
termination_by (n.childrenAt "modifiers").length - i.val
decreasing_by scalar_decr_tac

private def scanned (env : Full.CheckEnv) (pos : Nat) : Option Token :=
  match Initial.scan env.src pos .normal env.kind.mode with
  | .error _ => none
  | .ok t => some t

private theorem next_spec (src : Slice U8) (x : SourceFile) (pos : Usize) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    next src x pos ⦃ r => r.map specToken = scanned env pos.val ⦄ := by
  rw [next, SourceFile.kind, Std.bind_ok]
  apply WP.spec_bind (parser.full.file.mode_spec x.source_kind)
  intro mode hm
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro result read
  simp only [specGoal] at read
  simp only [scanned, bytes, ← kind, hm, ← read]
  cases result <;> exact (WP.spec_ok _).mpr rfl

private theorem break_eq (env : Full.CheckEnv) (pos : Nat) :
    (Full.breakBefore env pos).getD false = ((scanned env pos).any fun t =>
      if t.kind == .rightParen then (scanned env t.span.stop).any (·.precedingLineBreak)
      else t.precedingLineBreak) := by
  rw [Full.breakBefore, scanned]
  cases Initial.scan env.src pos .normal env.kind.mode with
  | error => rfl
  | ok t =>
    simp only [Option.any_some, scanned]
    cases t.kind == .rightParen with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases Initial.scan env.src t.span.stop .normal env.kind.mode <;> rfl

theorem broken_spec (src : Slice U8) (x : SourceFile) (pos : Usize) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    broken src x pos ⦃ r => r = (Full.breakBefore env pos.val).getD false ⦄ := by
  rw [broken, break_eq]
  apply WP.spec_bind (next_spec src x pos env bytes kind)
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr rfl
  | some item =>
    simp only [Option.map_some, Option.any_some, closes_eq, Std.bind_ok, specToken]
    cases specTokenKind item.kind == .rightParen with
    | false => exact token.Token.preceding_line_break_spec item
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (next_spec src x item.span.stop env bytes kind)
      intro got eq
      change _ = scanned env (specSpan item.span).stop at eq
      rw [← eq]
      cases got with
      | none => exact (WP.spec_ok _).mpr rfl
      | some arrow => exact token.Token.preceding_line_break_spec arrow

end seedbed_typescript.check.form_check
