import Proofs.TypeScript.Check.FullContainerOffset
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.container

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem nearest_loop_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (arrows : Bool) (fuel : Nat) (i skip : Usize)
    (room : (Full.CheckCursor.path fs).length - i.val < fuel) :
    nearest_loop x s arrows i skip ⦃ r => r.map Tag.view =
      Full.nearestContainer arrows skip.val ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  induction fuel generalizing i skip with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    rw [nearest_loop]
    apply WP.spec_bind path.depth
    intro size bound
    split
    next =>
      have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
      rw [List.drop_eq_getElem_cons inside]
      step as ⟨j, hj⟩
      have less : (Full.CheckCursor.path fs).length - j.val < fuel := by
        rw [hj, ← Nat.sub_sub]
        exact Nat.lt_of_lt_of_le (Nat.sub_one_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt inside)))
          (Nat.le_of_lt_succ room)
      split
      next =>
        step as ⟨k, hk⟩
        have count : skip.val = k.val + 1 := by scalar_tac
        rw [count, Full.ContainerPath.skip, ← hj]
        exact ih j k less
      next =>
        have zero : skip.val = 0 := by scalar_tac
        rw [zero, Full.ContainerPath.seek]
        apply WP.spec_bind (owner_spec all path i)
        intro parent eq
        rw [List.drop_eq_getElem_cons inside] at eq
        cases parent with
        | none => cases eq
        | some t =>
          have tag : t.view = (Full.CheckCursor.path fs)[i.val].parent.kind := Option.some.inj eq
          rw [← tag, ← hj]
          simp only [selected_eq, Std.bind_ok]
          cases Full.ContainerPath.selected arrows t.view with
          | true => exact (WP.spec_ok _).mpr rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (offset_spec all path j t)
            intro count he
            rw [← he]
            exact ih j count less
    next =>
      rw [List.drop_eq_nil_of_le (by scalar_tac), Full.ContainerPath.empty]
      exact (WP.spec_ok _).mpr rfl

theorem nearest_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (arrows : Bool) (i : Usize) :
    nearest x s arrows i ⦃ r => r.map Tag.view =
      Full.nearestContainer arrows 0 ((Full.CheckCursor.path fs).drop i.val) ⦄ :=
  nearest_loop_spec all path arrows _ i 0#usize (Nat.lt_succ_self _)

private theorem name_code {r : Role} {key : String} (hr : RoleRel r key) :
    r = 4#usize ↔ key = "name" := by
  have pos : Full.CheckView.roleKey (4#usize).val = some "name" := rfl
  constructor
  · intro eq
    subst r
    exact Option.some.inj (hr.symm.trans pos)
  · intro eq
    subst key
    have same := Full.CheckView.role_injective hr pos
    change (r : Usize) = 4#usize
    scalar_tac

private theorem named_eq (t : Tag) : named t = ok (Full.ContainerPath.named t.view) := by
  cases t <;> rfl

private theorem start_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    start x s ⦃ r => r.val = Full.ContainerPath.start (Full.CheckCursor.path fs) ⦄ := by
  rw [start]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got hv
  change (projection src x).Parent got (Full.CheckCursor.path fs)[0]? at hv
  rw [← List.head?_eq_getElem?] at hv
  generalize Full.CheckCursor.path fs = xs at hv ⊢
  cases xs with
  | nil =>
    cases hv
    exact (WP.spec_ok _).mpr rfl
  | cons a xs =>
    obtain ⟨parent, key⟩ := a
    cases hv with
    | some present hr =>
      have nameKey := name_code (key := key) hr
      rw [Full.ContainerPath.start]
      dsimp only
      split
      next eq =>
        have hit := nameKey.mp eq
        apply WP.spec_bind (all.header present)
        rintro _ ⟨info, rfl, hdr⟩
        simp only [named_eq, hdr.tag, hit, beq_self_eq_true, Bool.true_and, Std.bind_ok]
        cases Full.ContainerPath.named parent.kind <;> exact (WP.spec_ok _).mpr rfl
      next ne =>
        have off : (key == "name") = false := by simp [mt nameKey.mpr ne]
        rw [off]
        exact (WP.spec_ok _).mpr rfl

theorem top_level_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (n : Full.Node) :
    top_level x s ⦃ b => b = (Full.Visit.mk n (Full.CheckCursor.path fs)).topLevel ⦄ := by
  rw [top_level, Full.ContainerPath.top]
  apply WP.spec_bind (start_spec all path)
  rintro i index
  rw [← index]
  apply WP.spec_bind (nearest_spec all path true i)
  intro hit found
  rw [← found]
  cases hit <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.container
