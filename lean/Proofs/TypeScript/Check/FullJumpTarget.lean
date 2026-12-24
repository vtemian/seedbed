import Proofs.TypeScript.Check.FullJumpStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.jump

open Spec.TypeScript
open parser.full check_stack check_view source_file

variable {src : Slice U8} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}
    {label : Option Full.JumpCheck.Name}

private theorem target_loop_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize) (q : Query)
    (known : check_keys.Valid src q.label label) :
    target_loop src x s q i ⦃ r => r.map Fault.view =
      Full.findTarget (specSource src) q.continuing label q.iteration
        ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [target_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Full.JumpCheck.advance_target]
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
      apply WP.spec_bind (step_spec src all present hdr.tag q known)
      intro action eq
      rw [← eq]
      cases action with
      | Done => exact (WP.spec_ok _).mpr rfl
      | More loop =>
        step as ⟨j, hj⟩
        rw [← hj]
        exact target_loop_spec all path j { q with iteration := loop } known
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac), Full.JumpCheck.exhausted]
    simp only [key_is_some known]
    apply WP.spec_bind (fallback_spec q.continuing label.isSome)
    intro fault eq
    exact (WP.spec_ok _).mpr (congrArg some eq)
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem target_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (q : Query)
    (known : check_keys.Valid src q.label label) :
    target src x s q ⦃ r => r.map Fault.view =
      Full.findTarget (specSource src) q.continuing label q.iteration
        (Full.CheckCursor.path fs) ⦄ := by
  have found := target_loop_spec all path 0#usize q known
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  exact found

end seedbed_typescript.check.jump
