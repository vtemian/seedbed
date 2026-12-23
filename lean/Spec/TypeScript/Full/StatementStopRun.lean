import Spec.TypeScript.Full.JumpRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

theorem eval_incremental_checkedStop {src : Source} {extra : Rule → Bool} {ctx : Context}
    {pos : Nat} {r : Rule} (d : Nat) :
    eval (owner := r) src (run (incremental extra) src d) ctx pos
      (checkedStop (.ref .terminator)) = checkedStopReply src ctx pos d := by
  rw [← eval_checkedStop (r := r)]
  have same : run (incremental extra) src d .terminator =
      run grammar src d .terminator := incremental_available rfl
  simp only [checkedStop, eval_opt, eval, same]

end Spec.TypeScript.Full
