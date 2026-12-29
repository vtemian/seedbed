import Spec.TypeScript.Full.ReadGrowth

namespace Spec.TypeScript.Full.Read

open Initial
open JavaScript (specialize)

variable {Out : Rule → Type} {g : Grammar Out} {src : Input} {depth : Nat}
  {ctx : Context} {pos : Nat} {r : Rule} {extra : Rule → Bool}

theorem incremental_available (ha : available r = true) :
    Read.run (incremental extra) src depth r = Read.run grammar src depth r := by
  funext c p
  rcases run_stable (incremental_unrestrict extra) src depth r c p with ⟨s, hs⟩ | he
  · have failure := (run_fail_iff (src := src)).mpr hs
    have closed := (JavaScript.closed_specialize src.language grammar available).trans stage_closed
    have same : ∀ s, available s = true →
        specialize src.language grammar s = specialize src.language (incremental extra) s := by
      intro s hs
      simp [specialize, incremental, Graph.restrict, hs]
    rw [← Graph.runFrom_congr closed same depth src.entry ha] at failure
    exact hs.trans ((run_fail_iff (src := src)).mp failure).symm
  · exact he

theorem run_stage_available (src : Input) (depth : Nat) (r : Rule) (ha : available r = true) :
    Read.run stage src depth r = Read.run grammar src depth r := by
  have eq : stage = incremental (fun _ => false) := by
    funext k
    simp [stage, incremental, Graph.restrict]
  rw [eq]
  exact incremental_available ha

theorem run_missing (off : g r = none) :
    Read.run g src depth r ctx pos =
      if depth = 0 then .fail .exhausted else .fail (.pending r) := by
  cases depth with
  | zero => rfl
  | succ depth =>
    rw [ite_eq_right (Nat.succ_ne_zero depth), ← run_fail_iff]
    simp [runFrom, specialize, off]

theorem run_stage (src : Input) (depth : Nat) (r : Rule) (ctx : Context) (pos : Nat) :
    run stage src depth r ctx pos =
      if available r then run grammar src depth r ctx pos
      else if depth = 0 then .fail .exhausted else .fail (.pending r) := by
  by_cases ha : available r = true
  · rw [ite_eq_left ha, run_stage_available src depth r ha]
  · rw [ite_eq_right ha]
    exact run_missing (by rw [stage, Graph.restrict, ite_eq_right ha])

end Spec.TypeScript.Full.Read
