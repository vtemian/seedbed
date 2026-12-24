import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullChoiceMethodCheckMarks
import Spec.TypeScript.Full.CheckMethodSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.method_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

abbrev Found := Reports Full.ChoiceMethodCheck.group

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}

theorem report_spec {r : Rule} {g : Full.ChoiceGroup r} {emit : Result Issue}
    {answer : Full.ChoiceAnswer r} (seen : emit ⦃ i => Reports g (some i) answer ⦄) :
    (do let i ← emit; ok (some i)) ⦃ out => Reports g out answer ⦄ := by
  apply WP.spec_bind seen
  intro i hit
  exact (WP.spec_ok _).mpr hit

theorem modifiers_position (on : n.kind = .methodDeclaration) :
    (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers" := by
  rw [on]
  rfl

private theorem async_tag_eq (tag : Tag) : async_tag tag = ok (tag.view == .asyncKeyword) := by
  cases tag <;> rfl

private theorem bad_modifiers_spec {bytes : Source} (all : Complete bytes x)
    (incoming : At bytes x h n) (on : n.kind = .methodDeclaration) :
    bad_modifiers x h ⦃ r => r.map specSpan =
      Full.Methods.badModifiers (n.childrenAt "modifiers") ⦄ := by
  have pos := modifiers_position on
  have first := children_spec (k := 0#usize) all incoming pos 0#usize
  have second := children_spec (k := 0#usize) all incoming pos 1#usize
  rw [bad_modifiers]
  apply WP.spec_bind first
  intro got rel
  generalize n.childrenAt "modifiers" = xs at rel second ⊢
  cases xs with
  | nil =>
    cases rel
    exact (WP.spec_ok _).mpr rfl
  | cons a rest =>
    change ChildView bytes x got (some a) at rel
    cases rel with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [async_tag_eq, hdr.tag, Std.bind_ok, Full.Methods.badModifiers, bne]
      rcases Bool.eq_false_or_eq_true (a.kind == Full.Kind.asyncKeyword) with async | async
      · simp only [async, Bool.not_true, Bool.false_or, ↓reduceIte]
        apply WP.spec_bind second
        intro got2 rel2
        cases rest with
        | nil =>
          cases rel2
          exact (WP.spec_ok _).mpr rfl
        | cons b tail =>
          change ChildView bytes x got2 (some b) at rel2
          cases rel2
          exact (WP.spec_ok (some info.span)).mpr (congrArg some hdr.span)
      · simp only [async, Bool.not_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok (some info.span)).mpr (congrArg some hdr.span)

private theorem object_tail_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (stop : Usize) (endAt : stop.val = n.span.stop) :
    object_tail src x h stop ⦃ r => Found r (Full.Methods.objectTail (specSource src) n) ⦄ := by
  rw [object_tail, Full.Methods.objectTail]
  apply WP.spec_bind (roles.read_spec (key := 5#usize) (role := "questionToken") all incoming rfl)
  intro opt rel
  generalize n.atRole "questionToken" = question at rel ⊢
  cases rel with
  | some yes => exact report_spec (marks.emit_optional_spec _ _ yes.span)
  | none =>
    apply WP.spec_bind (roles.read_spec (key := 24#usize) (role := "exclamationToken")
      all incoming rfl)
    intro bang cell
    generalize n.atRole "exclamationToken" = punctuation at cell ⊢
    cases cell with
    | some yes => exact report_spec (marks.emit_definite_spec _ _ yes.span)
    | none =>
      apply WP.spec_bind (has_spec (key := 21#usize) (role := "body") all incoming rfl)
      rintro _ rfl
      cases n.hasRole "body" with
      | true => exact (WP.spec_ok _).mpr .none
      | false =>
        apply WP.spec_bind (accessor_check.last_scalar_spec src stop)
        intro last eq
        rw [endAt] at eq
        rw [Full.Signatures.final_eq, ← eq]
        cases last with
        | none => exact (WP.spec_ok _).mpr .none
        | some k => exact report_spec (marks.emit_missing_body_spec k _ rfl)

theorem object_member_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (on : n.kind = .methodDeclaration)
    (stop : Usize) (endAt : stop.val = n.span.stop) :
    object_member src x h stop ⦃ r => Found r (Full.Methods.objectMember (specSource src) n) ⦄ := by
  rw [object_member, Full.Methods.objectMember]
  apply WP.spec_bind (bad_modifiers_spec all incoming on)
  intro bad eq
  rw [← eq]
  cases bad with
  | some k => exact report_spec (marks.emit_object_modifiers_spec k _ rfl)
  | none => exact object_tail_spec all incoming stop endAt

end seedbed_typescript.check.method_check
