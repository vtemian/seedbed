import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JumpRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

theorem eval_incremental_checkedStop {src : Read.Input} {extra : Rule → Bool} {ctx : Context}
    {pos : Nat} {r : Rule} (d : Nat) :
    Doc.eval (owner := r) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (checkedStop (.ref .terminator)) = Read.checkedStopReply src ctx pos d := by
  rw [← Read.eval_checkedStop (src := src) (r := r)]
  have same : Read.run (incremental extra) src d .terminator =
      Read.run grammar src d .terminator := Read.incremental_available rfl
  simp only [checkedStop, Doc.eval_opt, Doc.eval, same]

end Spec.TypeScript.Full
