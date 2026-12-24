import Proofs.TypeScript.Check.FullMethodObject
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_path

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

theorem role_eq {r : Role} {key : String} (hr : RoleRel r key)
    (k : Usize) (expected : String) (known : Full.CheckView.roleKey k.val = some expected) :
    r = k ↔ key = expected := by
  constructor
  · intro eq
    subst r
    exact Option.some.inj (hr.symm.trans known)
  · intro eq
    subst key
    exact UScalar.eq_of_val_eq (Full.CheckView.role_injective hr known)

variable {src : Source} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem head_spec (path : (projection src x).Path s fs) :
    s.ancestor 0#usize ⦃ r => (projection src x).Parent r
      (Full.CheckCursor.path fs).head? ⦄ := by
  have zero {α : Type} (xs : List α) : xs[(0#usize).val]? = xs.head? := by cases xs <;> rfl
  simpa only [zero] using path.ancestor 0#usize

theorem after {α : Type} {xs : List α} {a : α} {tail : List α} {i j : Usize}
    (cut : xs.drop i.val = a :: tail) (move : j.val = i.val + 1) :
    xs.drop j.val = tail := by
  rw [move, ← List.drop_drop, cut, List.drop_succ_cons, List.drop_zero]

theorem room {a : Full.Ancestor} {tail : List Full.Ancestor} {i : Usize}
    (path : (projection src x).Path s fs)
    (cut : (Full.CheckCursor.path fs).drop i.val = a :: tail) : i.val < Usize.max := by
  obtain ⟨depth, _, len⟩ := parser.file.result_of_spec path.depth
  have card := congrArg List.length cut
  simp only [List.length_drop, List.length_cons] at card
  scalar_tac

end seedbed_typescript.check.type_path
