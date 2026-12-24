import Proofs.TypeScript.Check.FullChoiceTypeOperatorCheckMarks
import Proofs.TypeScript.Check.FullTypePath
import Spec.TypeScript.Full.CheckUniqueOwner
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_operator_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

abbrev Found := Reports Full.ChoiceTypeOperatorCheck.group

def Mods.view (m : Mods) : Full.TypeOperator.Mods := ⟨m.is_static, m.is_readonly⟩

private theorem static_tag_eq (t : Tag) : static_tag t = ok (t.view == .staticKeyword) := by
  cases t <;> rfl

private theorem readonly_tag_eq (t : Tag) : readonly_tag t = ok (t.view == .readonlyKeyword) := by
  cases t <;> rfl

private theorem add_spec {n : Full.Node} {info : Header} (st : Mods) (hdr : HeaderRel info n) :
    add st info.tag ⦃ r => r.view = Full.TypeOperator.add st.view n ⦄ := by
  obtain ⟨a,b⟩ := st
  cases a <;> cases b <;>
    simp only [add, static_tag_eq, readonly_tag_eq, hdr.tag, Std.bind_ok, Bool.false_eq_true,
      ↓reduceIte] <;> exact (WP.spec_ok _).mpr rfl

private def scanLoop (x : SourceFile) (h : Handle) (slot : Usize) : ListLoop Mods Mods where
  run i st := collect_loop i x h st slot
  done _ st := ok st
  body i st k := do
    let found ← header x k
    match found with
    | none => ok st
    | some info =>
      let next ← add st info.tag
      let j ← i + 1#usize
      collect_loop j x h next slot

private theorem unroll (x : SourceFile) (h : Handle) (slot : Usize) :
    (scanLoop x h slot).Unroll x h slot := by
  intro i st
  simp only [scanLoop]
  rw [collect_loop]
  rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem collect_spec (all : Complete src x) (node : At src x h n) :
    collect x h ⦃ r => r.view =
      Full.TypeOperator.collect Full.TypeOperator.empty (n.childrenAt "modifiers") ⦄ := by
  rw [collect]
  apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers")
    all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1]
    exact (WP.spec_ok _).mpr rfl
  | @some slot pos =>
    let goal := Full.TypeOperator.collect Full.TypeOperator.empty (n.childrenAt "modifiers")
    refine ListLoop.correct (scanLoop x h slot) all node pos (unroll x h slot)
      (fun _ st ps => Full.TypeOperator.collect st.view ps = goal)
      (fun r => r.view = goal) ?_ ?_ 0#usize ⟨false,false⟩ rfl
    · intro i st eq
      simp only [Full.TypeOperator.collect, List.any_nil, Bool.or_false] at eq
      exact (WP.spec_ok _).mpr eq
    · intro i st k v vs eq present room again
      rw [Full.TypeOperator.collect_cons] at eq
      simp only [scanLoop]
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      apply WP.spec_bind (add_spec st hdr)
      intro next updated
      step as ⟨j, move⟩
      exact again j next move (by change Full.TypeOperator.collect next.view vs = goal; rwa [updated])

theorem property_spec (all : Complete src x) (node : At src x h n) (field : Bool) :
    property x h field ⦃ r => Found r (Full.TypeOperator.property n field) ⦄ := by
  rw [property, Full.TypeOperator.property]
  apply WP.spec_bind (collect_spec all node)
  intro seen eq
  rw [← eq]
  have report :
      (do
        let got ← roles.read x h 4#usize
        match got with
        | none => ok none
        | some key =>
          if field then
            let i ← marks.emit_class_property key.span
            ok (some i)
          else
            let i ← marks.emit_property key.span
            ok (some i))
      ⦃ r => Found r ((n.atRole "name").map fun key =>
        if field then (⟨"class_property", by decide⟩, key.span)
        else (⟨"property", by decide⟩, key.span)) ⦄ := by
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = answer at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some key v hdr =>
      cases field
      · exact method_check.report_spec (marks.emit_property_spec key.span _ hdr.span)
      · exact method_check.report_spec (marks.emit_class_property_spec key.span _ hdr.span)
  obtain ⟨static_,readonly_⟩ := seen
  cases readonly_ <;> cases field <;> cases static_ <;>
    first | exact report | exact (WP.spec_ok _).mpr .none

end seedbed_typescript.check.type_operator_check
