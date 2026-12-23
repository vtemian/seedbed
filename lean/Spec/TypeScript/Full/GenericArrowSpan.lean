import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.GenericArrowHeadRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d stop : Nat} {left : Token}
  {ps : Delimited} {tr : Derivation} {call : Call Value}

private theorem typeParameters_start (hs : scan src pos .normal ctx.mode = .ok left)
    (hit : eval src call ctx pos typeParameters = .hit ps stop tr) :
    ps.span.start = left.span.start := by
  obtain ⟨_, _, body, _⟩ := eval_tag_hit.mp hit
  obtain ⟨e, parsed, rfl⟩ := eval_map_hit.mp body
  obtain ⟨_, _, _, _, _, hl, _, _, _⟩ := eval_delimited_hit.mp parsed
  have eq := ScanResult.ok.inj ((normalToken_hit hl).1.symm.trans hs)
  exact congrArg (fun t : Token => t.span.start) eq

theorem generic_head_start (hs : scan src pos .normal ctx.mode = .ok left)
    (hit : run (incremental driverRules) src d .generic_arrow_head ctx pos = .hit ps stop tr) :
    ps.span.start = left.span.start := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_incremental_generic_arrow_head (extra := driverRules) d rfl, genericArrowHeadReply] at hit
    split at hit
    · contradiction
    · contradiction
    unfold markReply at hit
    split at hit
    · contradiction
    next value q body child =>
      cases hit
      cases d with
      | zero => cases child
      | succ d =>
        rw [run, incremental_step (extra := driverRules) (r := .type_parameters)
          (body := typeParameters) rfl rfl] at child
        exact typeParameters_start (call := run (incremental driverRules) src d) hs child

end Spec.TypeScript.Full
