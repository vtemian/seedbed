import Spec.TypeScript.Closed
import Spec.TypeScript.GraphCongr

namespace Spec.TypeScript.Initial.Graph

variable {Out : Rule → Type} {g other : Grammar Out} {keep : Rule → Bool}
  {r : Rule} {src : Source}

theorem runFrom_congr (hc : closed g keep = true) (same : ∀ s, keep s = true → g s = other s)
    (depth : Nat) (entry : Option Nat) (hr : keep r = true) :
    runFrom g src depth entry r = runFrom other src depth entry r := by
  induction depth generalizing entry r with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨body, info, hb, hi, edges⟩ := closedAt_sound (closed_iff.mp hc r hr)
    funext ctx pos
    simp only [runFrom, ← same r hr, hb]
    apply eval_inJSDoc_congr hi
    intro e mem s hs
    exact ih _ (edges e mem s hs)

theorem run_congr (hc : closed g keep = true) (same : ∀ s, keep s = true → g s = other s)
    (depth : Nat) (hr : keep r = true) : run g src depth r = run other src depth r :=
  runFrom_congr hc same depth none hr

theorem runFile_congr (hc : closed g keep = true) (same : ∀ s, keep s = true → g s = other s)
    (depth : Nat) (hr : keep .file = true) (ctx : Context) :
    runFile g src ctx depth = runFile other src ctx depth := by
  rw [runFile, runFile, run_congr hc same depth hr]

def restrict (g : Grammar Out) (keep : Rule → Bool) : Grammar Out :=
  fun s => if keep s then g s else none

theorem run_restrict (hc : closed g keep = true) (depth : Nat) (hr : keep r = true) :
    run (restrict g keep) src depth r = run g src depth r := by
  exact (run_congr hc (fun s hs => by simp [restrict, hs]) depth hr).symm

end Spec.TypeScript.Initial.Graph
