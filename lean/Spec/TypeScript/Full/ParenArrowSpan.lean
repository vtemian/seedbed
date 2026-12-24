import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.ParenthesizedHeadRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos d stop : Nat} {left : Token}
  {ps : Delimited} {tr : Derivation} {call : Call Value}

private theorem opening_start {inner : Body .parameter_list (Items Node)}
    {right : Body .parameter_list Token} {e : Enclosed (Items Node)}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left)
    (hit : Doc.eval src.entry src.bytes call ctx pos (.delimited (tok .leftParen) inner right) = .hit e stop tr) :
    e.span.start = left.span.start := by
  obtain ⟨_, _, _, _, _, hl, _, _, _⟩ := Doc.eval_delimited_hit.mp hit
  have eq := ScanResult.ok.inj ((Read.normalToken_hit (src := src) hl).1.symm.trans hs)
  exact congrArg (fun t : Token => t.span.start) eq

private theorem parameterList_start (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left)
    (hit : Doc.eval src.entry src.bytes call ctx pos parameterList = .hit ps stop tr) :
    ps.span.start = left.span.start := by
  obtain ⟨_, _, body, _⟩ := Doc.eval_tag_hit.mp hit
  rw [Doc.eval] at body
  split at body
  · obtain ⟨e, parsed, rfl⟩ := Doc.eval_map_hit.mp body
    exact opening_start (src := src) hs parsed
  · obtain ⟨⟨_, e⟩, both, rfl⟩ := Doc.eval_map_hit.mp body
    obtain ⟨p, _, _, hg, parsed, _⟩ := Doc.eval_seq_hit.mp both
    have same : p = pos := by
      simp only [Doc.eval] at hg
      split at hg
      · exact (Reply.hit.inj hg).2.1.symm
      · contradiction
    subst p
    exact opening_start (src := src) hs parsed

theorem parenthesized_start (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left)
    (hit : Read.run (incremental driverRules) src d .parenthesized_head ctx pos = .hit ps stop tr) :
    ps.span.start = left.span.start := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_incremental_parenthesized_head (extra := driverRules) d rfl] at hit
    unfold markReply at hit
    split at hit
    · contradiction
    next value q body child =>
      cases hit
      cases d with
      | zero => cases child
      | succ d =>
        rw [Read.incremental_step (extra := driverRules) (r := .parameter_list)
          (body := parameterList) rfl rfl (by decide), Read.eval] at child
        exact parameterList_start (src := src) (call := Read.run (incremental driverRules) src d) hs child

end Spec.TypeScript.Full
