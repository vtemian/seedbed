import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullChoiceGenericParameterMarks
import Spec.TypeScript.Full.CheckGenericSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.generic_parameter

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

abbrev Found := Reports Full.ChoiceGenericParameter.group

private def known (prior : List Full.Kind) : Seen :=
  ⟨prior.contains .inKeyword, prior.contains .outKeyword⟩

private theorem input_eq (tag : Tag) : input tag = ok (tag.view == .inKeyword) := by
  cases tag <;> rfl

private theorem output_eq (tag : Tag) : output tag = ok (tag.view == .outKeyword) := by
  cases tag <;> rfl

private theorem const_eq (tag : Tag) : const_token tag = ok (tag.view == .constKeyword) := by
  cases tag <;> rfl

private theorem variance_eq (tag : Tag) : variance tag = ok (Full.Generics.variance tag.view) := by
  unfold variance
  cases tag <;> dsimp only <;> rw [Std.bind_ok] <;> rfl

private theorem remember_eq (tag : Tag) (prior : List Full.Kind) :
    remember (known prior) tag = ok (known (tag.view :: prior)) := by
  simp only [remember, input_eq, output_eq, Std.bind_ok, known]
  have next (k : Full.Kind) :
      (tag.view :: prior).contains k = ((tag.view == k) || prior.contains k) := by
    rw [List.contains_cons, BEq.comm]
  rw [next, next]
  cases tag.view == .inKeyword <;> cases tag.view == .outKeyword <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Bool.false_or, Bool.true_or] <;> rfl

private theorem modifier_spec {info : Header} {m : Full.Node}
    (header : HeaderRel info m) (owner : Tag) (prior : List Full.Kind) :
    modifier owner (known prior) info ⦃ r => Found r
      (Full.Generics.modifier owner.view prior m) ⦄ := by
  simp only [modifier, known, input_eq, output_eq, const_eq, variance_eq,
    signature_eq, accessor_check.class_like_eq, Full.Generics.modifier, header.tag,
    bne, Std.bind_ok]
  by_cases hc : m.kind = .constKeyword
  · simp only [hc, beq_self_eq_true, ↓reduceIte]
    cases owner.view.signature <;> cases owner.view.classLike <;>
      first | exact (WP.spec_ok _).mpr .none
            | exact method_check.report_spec (marks.emit_constant_spec info.span _ header.span)
  simp only [beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ↓reduceIte]
  by_cases hi : m.kind = .inKeyword
  · simp only [hi, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_eq_true]
    by_cases a : Full.Generics.variance owner.view = true
    · simp only [a, ↓reduceIte]
      exact method_check.report_spec (marks.emit_variance_spec info.span _ header.span)
    by_cases b : prior.contains .inKeyword = true
    · simp only [a, b, Bool.false_eq_true, ↓reduceIte]
      exact method_check.report_spec (marks.emit_repeated_spec info.span _ header.span)
    by_cases c : prior.contains .outKeyword = true
    · simp only [a, b, c, Bool.false_eq_true, ↓reduceIte]
      exact method_check.report_spec (marks.emit_order_spec info.span _ header.span)
    simp only [a, b, c, Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr .none
  by_cases ho : m.kind = .outKeyword
  · simp only [ho, beq_self_eq_true, ↓reduceIte,
      show (Full.Kind.outKeyword == .inKeyword) = false from rfl, Bool.false_eq_true,
      Bool.not_true, Bool.and_false, Bool.false_and]
    by_cases a : Full.Generics.variance owner.view = true
    · simp only [a, ↓reduceIte]
      exact method_check.report_spec (marks.emit_variance_spec info.span _ header.span)
    by_cases c : prior.contains .outKeyword = true
    · simp only [a, c, Bool.false_eq_true, ↓reduceIte]
      exact method_check.report_spec (marks.emit_repeated_spec info.span _ header.span)
    simp only [a, c, Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr .none
  simp only [beq_eq_false_iff_ne.mpr hi, beq_eq_false_iff_ne.mpr ho]
  exact method_check.report_spec (marks.emit_modifier_spec info.span _ header.span)

private def walk (x : SourceFile) (h : Handle) (owner : Tag) :
    ListLoop Seen (Option Issue) where
  run i st := modifiers_loop i x h owner st
  done _ _ := ok none
  body i st k := do
    let found ← header x k
    match found with
    | none => ok none
    | some info =>
      let issue ← modifier owner st info
      match issue with
      | none =>
        let seen ← remember st info.tag
        let j ← i + 1#usize
        modifiers_loop j x h owner seen
      | some _ => ok issue

private theorem unroll (x : SourceFile) (h : Handle) (owner : Tag) :
    (walk x h owner).Unroll x h 0#usize := by
  intro i st
  simp only [walk]
  rw [modifiers_loop]
  rfl

private def pending (owner : Tag) (ms : List Full.Node) (_ : Usize) (st : Seen)
    (tail : List Full.Node) : Prop :=
  ∃ prior, st = known prior ∧
    Full.genericModifiers owner.view prior tail = Full.genericModifiers owner.view [] ms

theorem modifiers_spec {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .typeParameter) (owner : Tag) :
    modifiers x h owner ⦃ r => Found r
      (Full.genericModifiers owner.view [] (n.childrenAt "modifiers")) ⦄ := by
  have pos : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers" := by
    rw [on]
    rfl
  rw [modifiers]
  refine ListLoop.correct (walk x h owner) all incoming pos (unroll x h owner)
    (pending owner (n.childrenAt "modifiers")) (fun r => Found r
      (Full.genericModifiers owner.view [] (n.childrenAt "modifiers"))) ?_ ?_ 0#usize (known []) ⟨[], rfl, rfl⟩
  · rintro i st ⟨prior, rfl, eq⟩
    rw [← eq, Full.genericModifiers]
    exact (WP.spec_ok _).mpr .none
  · rintro i st k v vs ⟨prior, rfl, eq⟩ present room again
    rw [Full.Generics.modifiers_next] at eq
    simp only [walk]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (modifier_spec hdr owner prior)
    intro issue rel
    generalize Full.Generics.modifier owner.view prior v = result at rel eq
    cases rel with
    | none =>
      rw [remember_eq, hdr.tag, Std.bind_ok]
      step as ⟨j, move⟩
      exact again j _ move ⟨_, rfl, eq⟩
    | hit member span =>
      rw [← eq]
      exact (WP.spec_ok _).mpr (.hit member span)

end seedbed_typescript.check.generic_parameter
