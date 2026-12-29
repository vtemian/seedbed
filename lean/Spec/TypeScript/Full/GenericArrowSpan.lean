import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.GenericArrowHeadRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos d stop : Nat} {left : Token}
  {ps : Delimited} {tr : Derivation} {call : Call Value}

private theorem typeParameters_start (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left)
    (hit : Doc.eval src.entry src.bytes call ctx pos typeParameters = .hit ps stop tr) :
    ps.span.start = left.span.start := by
  obtain ⟨_, _, body, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, parsed, rfl⟩ := Doc.eval_map_hit.mp body
  obtain ⟨_, _, _, _, _, hl, _, _, _⟩ := Doc.eval_delimited_hit.mp parsed
  have eq := ScanResult.ok.inj ((Read.normalToken_hit (src := src) hl).1.symm.trans hs)
  exact congrArg (fun t : Token => t.span.start) eq

theorem generic_head_start (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left)
    (hit : Read.run (incremental driverRules) src d .generic_arrow_head ctx pos = .hit ps stop tr) :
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
        rw [Read.incremental_angle (extra := driverRules) (r := .type_parameters)
          (body := typeParameters) rfl rfl rfl, Read.eval] at child
        split at child
        case isFalse => contradiction
        exact typeParameters_start (src := src) (call := Read.run (incremental driverRules) src d) hs child

end Spec.TypeScript.Full
