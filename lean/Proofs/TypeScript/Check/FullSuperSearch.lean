import Proofs.TypeScript.Check.FullSuperResolve
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.super_check

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Route.view : Route → Full.SuperCheck.Route
  | .Computed => .computed
  | .Decorator => .decorator
  | .Arrow => .arrow
  | .Boundary => .boundary
  | .Member => .member
  | .Pass => .pass

private theorem route_spec (t : Tag) :
    route t ⦃ r => r.view = Full.SuperCheck.route t.view ⦄ := by
  cases t <;> simp only [route, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

variable {src : Source} {file : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem search_loop_spec (all : Complete src file)
    (path : (projection src file).Path s fs) (invoke : Bool) (i skip : Usize) (computed : Bool)
    (fuel : Nat) (room : (Full.CheckCursor.path fs).length - i.val < fuel) :
    search_loop file s invoke i skip computed ⦃ r => r.map Fault.view =
      Full.superPath invoke computed skip.val ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  induction fuel generalizing i skip computed with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    rw [search_loop.eq_def]
    apply WP.spec_bind path.depth
    intro size bound
    split
    next =>
      have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
      rw [List.drop_eq_getElem_cons inside]
      have advance : (i + 1#usize) ⦃ r => r.val = i.val + 1 ⦄ := by step; scalar_tac
      apply WP.spec_bind advance
      intro j hj
      have less : (Full.CheckCursor.path fs).length - j.val < fuel := by
        rw [hj, ← Nat.sub_sub]
        exact Nat.lt_of_lt_of_le (Nat.sub_one_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt inside)))
          (Nat.le_of_lt_succ room)
      split
      next =>
        have decrease : (skip - 1#usize) ⦃ r => r.val = skip.val - 1 ⦄ := by step; scalar_tac
        apply WP.spec_bind decrease
        intro k hk
        have count : skip.val = k.val + 1 := by scalar_tac
        rw [count, Full.SuperCheck.skip, ← hj]
        exact ih j k computed less
      next =>
        have z : skip = 0#usize := by scalar_tac
        subst skip
        rw [show (0#usize).val = 0 from rfl, Full.SuperCheck.advance, ← hj]
        have atParent := path.ancestor i
        rw [List.getElem?_eq_getElem inside] at atParent
        apply WP.spec_bind atParent
        intro frame valid
        generalize (Full.CheckCursor.path fs)[i.val] = ancestor at valid ⊢
        obtain ⟨parent, label⟩ := ancestor
        cases valid with
        | @some f _ _ seen _ =>
          apply WP.spec_bind (all.header seen)
          rintro _ ⟨info, rfl, hdr⟩
          apply WP.spec_bind (route_spec info.tag)
          intro r eq
          rw [hdr.tag] at eq
          rw [← eq]
          cases r with
          | Computed => exact ih j 1#usize true less
          | Decorator =>
            apply WP.spec_bind (after_decorator_spec all path j)
            intro count he
            change (_ : Result (Option Fault)) ⦃ r => r.map Fault.view = Full.superPath invoke computed
              (Full.decoratorSkip _) _ ⦄
            rw [← he]
            exact ih j count computed less
          | Arrow =>
            cases invoke with
            | true =>
              apply WP.spec_bind (illegal_spec true computed)
              intro fault bad
              exact (WP.spec_ok _).mpr (congrArg some bad)
            | false => exact ih j 0#usize computed less
          | Boundary =>
            apply WP.spec_bind (illegal_spec invoke computed)
            intro fault bad
            exact (WP.spec_ok _).mpr (congrArg some bad)
          | Member =>
            exact owner.resolve_spec all path j ⟨invoke, computed, f.parent, info.tag⟩ seen hdr.tag
          | Pass => exact ih j 0#usize computed less
    next =>
      rw [List.drop_eq_nil_of_le (by scalar_tac), Full.superPath]
      apply WP.spec_bind (illegal_spec invoke computed)
      intro fault bad
      exact (WP.spec_ok _).mpr (congrArg some bad)

theorem search_spec (all : Complete src file) (path : (projection src file).Path s fs)
    (invoke : Bool) :
    search file s invoke ⦃ r => r.map Fault.view =
      Full.superPath invoke false 0 (Full.CheckCursor.path fs) ⦄ := by
  have found := search_loop_spec all path invoke 0#usize 0#usize false _ (Nat.lt_succ_self _)
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  exact found

end seedbed_typescript.check.super_check
