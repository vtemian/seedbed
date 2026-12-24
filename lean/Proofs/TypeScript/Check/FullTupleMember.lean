import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckTupleRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.tuple

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

theorem tuple_eq (t : Tag) : tuple t = ok (t.view == .tupleType) := by
  cases t <;> rfl

theorem named_eq (t : Tag) : named t = ok (t.view == .namedTupleMember) := by
  cases t <;> rfl

theorem rest_eq (t : Tag) : rest t = ok (t.view == .restType) := by
  cases t <;> rfl

theorem optional_eq (t : Tag) : optional t = ok (t.view == .optionalType) := by
  cases t <;> rfl

theorem array_eq (t : Tag) : array t = ok (t.view == .arrayType) := by
  cases t <;> rfl

private theorem grouped_eq (t : Tag) : grouped t = ok (t.view == .parenthesizedType) := by
  cases t <;> rfl

private theorem operator_eq (t : Tag) : operator t = ok (t.view == .typeOperator) := by
  cases t <;> rfl

private theorem readonly_token_eq (t : token.TokenKind) :
    readonly_token t = ok (specTokenKind t == .kwReadonly) := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node} {tag : Tag}

theorem rest_member_spec (all : Complete src x) (node : At src x h n)
    (ht : tag.view = n.kind) :
    rest_member x h tag ⦃ r => r = Full.restMember n ⦄ := by
  unfold rest_member
  simp only [rest_eq, named_eq, ht, Std.bind_ok, Full.restMember]
  by_cases on : n.kind = .namedTupleMember
  · simp only [on, beq_self_eq_true, Bool.true_and, Full.Node.hasRole]
    apply WP.spec_bind (at_spec (k := 0#usize) (role := "dotDotDotToken") all node
      (by rw [on]; rfl))
    intro got found
    generalize n.atRole "dotDotDotToken" = result at found ⊢
    cases found <;> exact (WP.spec_ok _).mpr rfl
  · simp only [beq_eq_false_iff_ne.mpr on, Bool.false_and, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]
    cases (n.kind == .restType) <;> exact (WP.spec_ok _).mpr rfl

theorem optional_member_spec (all : Complete src x) (node : At src x h n)
    (ht : tag.view = n.kind) :
    optional_member x h tag ⦃ r => r = Full.TupleCheck.optionalMember n ⦄ := by
  unfold optional_member
  simp only [optional_eq, named_eq, ht, Std.bind_ok, Full.TupleCheck.optionalMember]
  by_cases on : n.kind = .namedTupleMember
  · simp only [on, beq_self_eq_true, Bool.true_and, Full.Node.hasRole]
    apply WP.spec_bind (at_spec (k := 2#usize) (role := "questionToken") all node
      (by rw [on]; rfl))
    intro got found
    generalize n.atRole "questionToken" = result at found ⊢
    cases found <;> exact (WP.spec_ok _).mpr rfl
  · simp only [beq_eq_false_iff_ne.mpr on, Bool.false_and, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]
    cases (n.kind == .optionalType) <;> exact (WP.spec_ok _).mpr rfl

theorem eligible_spec (all : Complete src x) (node : At src x h n) (onlyRest : Bool) :
    eligible x h onlyRest ⦃ r => r = (!onlyRest || Full.restMember n) ⦄ := by
  rw [eligible]
  cases onlyRest
  · exact (WP.spec_ok _).mpr rfl
  · apply WP.spec_bind (all.header node)
    rintro _ ⟨info, rfl, hdr⟩
    exact rest_member_spec all node hdr.tag

private theorem token_value {v : Value} {k : TokenKind}
    (val : DataRel src x v (.token (some k))) :
    ∃ word, v = .Token (some word) ∧ specTokenKind word = k := by
  generalize eq : Full.CheckView.Payload.token (some k) = payload at val
  cases val with
  | token word =>
    cases word with
    | none => cases Full.CheckView.Payload.token.inj eq
    | some w =>
      have key := Full.CheckView.Payload.token.inj eq
      exact ⟨w, rfl, (Option.some.inj key).symm⟩
  | _ => contradiction

private theorem readonly_spec (all : Complete src x) (node : At src x h n)
    (on : n.kind = .typeOperator) :
    readonly x h ⦃ r => r = Full.restWrapper n ⦄ := by
  obtain ⟨span, kind, fs, flags⟩ := n
  change kind = .typeOperator at on
  subst kind
  cases fs with
  | token k hk more =>
    rw [readonly]
    apply WP.spec_bind (all.fields node 0#usize)
    intro got found
    change Read src x got (some ⟨"operator", .token (some k)⟩) at found
    cases found with
    | cell _ val =>
      obtain ⟨word, key, eq⟩ := token_value val
      simp only [key, readonly_token_eq, eq]
      apply (WP.spec_ok _).mpr
      cases k <;> rfl

private theorem plain_wrapper (off : n.kind ≠ .typeOperator) :
    Full.restWrapper n = (n.kind == .parenthesizedType || Full.restMember n) := by
  obtain ⟨span, kind, fs, flags⟩ := n
  change kind ≠ .typeOperator at off
  cases kind <;> first | contradiction | rfl

theorem wrapper_spec (all : Complete src x) (node : At src x h n) (ht : tag.view = n.kind) :
    wrapper x h tag ⦃ r => r = Full.restWrapper n ⦄ := by
  simp only [wrapper, operator_eq, grouped_eq, ht, Std.bind_ok, beq_iff_eq]
  by_cases on : n.kind = .typeOperator
  · rw [ite_eq_left on]
    exact readonly_spec all node on
  rw [ite_eq_right on, plain_wrapper on]
  by_cases grouped : n.kind = .parenthesizedType
  · simp only [grouped, ↓reduceIte, beq_self_eq_true, Bool.true_or]
    exact (WP.spec_ok _).mpr rfl
  · simp only [grouped, ↓reduceIte, beq_eq_false_iff_ne.mpr grouped, Bool.false_or]
    exact rest_member_spec all node ht

end seedbed_typescript.check.tuple
