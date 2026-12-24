import Proofs.TypeScript.Check.FullFlowWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.flow

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

theorem is_boundary_eq (t : Tag) : is_boundary t = ok t.view.jumpBoundary := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem boundary_loop_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (i : Usize) :
    boundary_loop x s i ⦃ r => r.map Tag.view =
      Full.AbruptCheck.boundary ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [boundary_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Full.AbruptCheck.boundary_step]
    have atParent := path.ancestor i
    rw [List.getElem?_eq_getElem inside] at atParent
    apply WP.spec_bind atParent
    intro frame valid
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor at valid ⊢
    obtain ⟨parent, role⟩ := ancestor
    cases valid with
    | some present _ =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [is_boundary_eq, hdr.tag, Std.bind_ok]
      cases parent.kind.jumpBoundary with
      | true => exact (WP.spec_ok _).mpr (congrArg some hdr.tag)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨j, hj⟩
        rw [← hj]
        exact boundary_loop_spec all path j
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem boundary_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    boundary x s ⦃ r => r.map Tag.view = Full.AbruptCheck.boundary (Full.CheckCursor.path fs) ⦄ := by
  have found := boundary_loop_spec all path 0#usize
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  exact found

end seedbed_typescript.check.flow
