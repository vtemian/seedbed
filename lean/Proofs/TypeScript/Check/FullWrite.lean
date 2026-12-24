import Proofs.TypeScript.Check.FullReference
import Proofs.TypeScript.Check.FullWritePath
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.write

open Spec.TypeScript
open parser.full check_stack check_view source_file

theorem literal_eq (t : Tag) : literal t = ok t.view.literalPattern := by
  cases t <;> rfl

private theorem candidate_eq (t : Tag) : candidate t = ok (Full.WriteCheck.candidate t.view) := by
  cases t <;> simp only [candidate, Std.bind_ok] <;> rfl

private theorem array_part_eq (t : Tag) :
    array_part t = ok (t.view == .arrayLiteralExpression || t.view == .spreadElement) := by
  cases t <;> rfl

private theorem property_eq (t : Tag) : property t = ok (t.view == .propertyAssignment) := by
  cases t <;> rfl

variable {src : Source} {file : SourceFile} {node : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem nested_eq {key : String} {r : Role} (hr : RoleRel r key)
    {t : Tag} (ht : t.view = n.kind) :
    nested t r = ok (Full.WriteCheck.nested ⟨n, key⟩) := by
  simp only [nested, Full.WriteCheck.nested, array_part_eq, property_eq,
    site.role_eq hr 7#usize "initializer" rfl, ht, Std.bind_ok]
  cases n.kind == .arrayLiteralExpression || n.kind == .spreadElement <;>
    cases n.kind == .propertyAssignment <;> rfl

theorem simple_spec (all : Complete src file) (incoming : At src file node n)
    {t : Tag} (ht : t.view = n.kind) :
    simple file node t ⦃ r => r = n.simpleAssignment ⦄ := by
  rw [simple, binary_eq, ht, Std.bind_ok, Full.WriteCheck.simple]
  cases n.kind == .binaryExpression with
  | false => exact (WP.spec_ok _).mpr rfl
  | true => exact symbol_spec all incoming .Equal

private theorem eligible_spec (all : Complete src file) (incoming : At src file node n)
    {t : Tag} (ht : t.view = n.kind) :
    eligible file node t ⦃ r => r = (Full.WriteCheck.candidate n.kind && !n.simpleAssignment) ⦄ := by
  simp only [eligible, candidate_eq, binary_eq, ht, Std.bind_ok, Full.WriteCheck.simple]
  cases Full.WriteCheck.candidate n.kind with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases n.kind == .binaryExpression with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (symbol_spec all incoming .Equal)
      intro b good
      change b = Full.WriteCheck.symbol .equal n at good
      rw [← good]
      cases b <;> exact (WP.spec_ok _).mpr rfl

private theorem selected_spec (all : Complete src file) (incoming : At src file node n)
    (stack : (projection src file).Path s fs) :
    selected file node s ⦃ r => r = Full.WriteCheck.selected n (Full.CheckCursor.path fs) ⦄ := by
  rw [selected]
  apply WP.spec_bind (stack.ancestor 0#usize)
  intro got hv
  generalize hxs : Full.CheckCursor.path fs = xs at hv ⊢
  cases xs with
  | nil =>
    cases hv
    exact (WP.spec_ok _).mpr rfl
  | cons a xs =>
    obtain ⟨parent, key⟩ := a
    cases hv with
    | some seen hr =>
      apply WP.spec_bind (all.header seen)
      rintro _ ⟨owner, rfl, rel⟩
      rw [Full.WriteCheck.selected]
      dsimp only
      rw [binary_eq, rel.tag, Std.bind_ok]
      cases parent.kind == .binaryExpression with
      | true =>
        rw [ite_eq_left rfl, site.role_eq hr 72#usize "left" rfl, Std.bind_ok, ite_eq_left rfl,
          Full.WriteCheck.direct]
        cases key == "left" with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (all.header incoming)
          rintro _ ⟨info, rfl, hdr⟩
          dsimp only
          rw [literal_eq, hdr.tag, Std.bind_ok, Bool.true_and]
          cases n.kind.literalPattern
          · rw [ite_eq_right Bool.false_ne_true, Std.bind_ok]
            exact symbol_spec all seen .Any
          · rw [ite_eq_left rfl, Std.bind_ok]
            exact symbol_spec all seen .Compound
      | false =>
        rw [ite_eq_right Bool.false_ne_true, nested_eq hr rel.tag, Std.bind_ok, ite_eq_right Bool.false_ne_true,
          Bool.and_assoc, Bool.and_assoc]
        cases Full.WriteCheck.nested ⟨parent, key⟩ with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (all.header incoming)
          rintro _ ⟨info, rfl, hdr⟩
          apply WP.spec_bind (eligible_spec all incoming hdr.tag)
          intro good eq
          simp only [Bool.true_and, ← Bool.and_assoc, ← eq]
          cases good with
          | false => exact (WP.spec_ok _).mpr rfl
          | true =>
            have proceed := path.assigned_spec all stack
            rw [hxs] at proceed
            exact proceed

theorem check_assignment_target_using (src : Slice U8) (all : Complete (specSource src) file)
    (incoming : At (specSource src) file node n)
    (stack : (projection (specSource src) file).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : file.source_kind.spec = env.kind) :
    check_assignment_target src file node s ⦃ r => r.Rel
      (Full.WriteCheck.invalid.run env ⟨n, Full.CheckCursor.path fs⟩)
      (Full.WriteCheck.optional.run env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  rw [check_assignment_target, Full.WriteCheck.invalid_run, Full.WriteCheck.optional_run]
  apply WP.spec_bind (selected_spec all incoming stack)
  rintro _ rfl
  unfold Full.WriteCheck.assign
  cases Full.WriteCheck.selected n (Full.CheckCursor.path fs)
  · exact reference.empty_spec
  · exact reference.check_spec src all incoming env bytes kind

theorem check_update_target_using (src : Slice U8) (all : Complete (specSource src) file)
    (incoming : At (specSource src) file node n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : file.source_kind.spec = env.kind)
    (path : List Full.Ancestor) :
    check_update_target src file node ⦃ r => r.Rel
      (Full.WriteCheck.badUpdate.run env ⟨n, path⟩)
      (Full.WriteCheck.optionalUpdate.run env ⟨n, path⟩) ⦄ := by
  rw [check_update_target, Full.WriteCheck.badUpdate_run, Full.WriteCheck.optionalUpdate_run]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  apply WP.spec_bind (writes_spec all incoming hdr.tag)
  rintro _ rfl
  unfold Full.WriteCheck.update
  cases n.writesOperand with
  | false => exact reference.empty_spec
  | true =>
    apply WP.spec_bind (roles.first_spec (key := 107#usize) (role := "operand") all incoming rfl)
    intro got edge
    generalize n.atRole "operand" = child at edge ⊢
    cases edge with
    | none => exact reference.empty_spec
    | some atChild => exact reference.check_spec src all atChild env bytes kind

end seedbed_typescript.check.write
