import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ProbeParameterContinue

namespace Spec.TypeScript.Full

open Initial

def probeParameterListReply (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then
      markReply .parameter_list "parameters" pos
        (prependReply {tokens := [left]}
          (probeParameterTail src d extra ctx left.span.start (emptyArrayItems left.span.stop)
            (src.bytes.length - left.span.stop + 1)))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem bindProbeHit {α β : Type} (x : α) (q : Nat) (tr : Derivation)
    (next : α → Nat → Reply β) :
    bindReply (.hit x q tr) next = prependReply tr (next x q) := by
  cases h : next x q <;> simp [bindReply, h, prependReply]

private def probeParameterGuard : Body .parameter_list Context :=
  .guard (fun ctx _ => ctx.flags.typeProbe) .context

private theorem eval_probeParameterGuard (probe : ctx.flags.typeProbe = true) :
    Doc.eval src.entry src.bytes call ctx pos probeParameterGuard = .hit ctx pos {} := by
  simp [probeParameterGuard, Doc.eval, probe]

private theorem eval_probeParameterList (probe : ctx.flags.typeProbe = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos probeParameterList =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok left =>
        if left.kind = .leftParen then prependReply {tokens := [left]}
          (probeParameterTail src d extra ctx left.span.start (emptyArrayItems left.span.stop)
            (src.bytes.length - left.span.stop + 1))
        else .fail .miss := by
  change Doc.eval (owner := .parameter_list) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
    (.map (fun (_, e) => (⟨e.span, e.value⟩ : Delimited)) (.seq probeParameterGuard
      (.delimited (tok .leftParen) probeParameterItems (typeClose .rightParen
        (requiredRight .rightParen))))) = _
  simp only [Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, eval_probeParameterGuard (src := src) probe,
    eval_probeParameterItems (src := src), bindReply_assoc, bindReply_pure, Enclosed.span]
  rw [tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, bindProbeHit, probeParameterTail]
      cases hi : probeParameterRest src d extra ctx (emptyArrayItems left.span.stop)
          (src.bytes.length - left.span.stop + 1) with
      | fail why =>
        cases why
        case miss => exact False.elim (probeParameterRest_committed hi)
        all_goals rfl
      | hit done stop tr =>
        have span : done.span.stop = stop := congrArg Span.stop (probeParameterRest_span hi)
        simp only [cutReply, bindProbeHit]
        exact congrArg (prependReply {tokens := [left]}) (congrArg (prependReply tr)
          (eval_probeParameterFinish (src := src) (call := Read.run (incremental extra) src d)
            (start := left.span.start) probe span))
    · simp [hk, bindReply]

theorem eval_parameterList_probe (probe : ctx.flags.typeProbe = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos parameterList =
      probeParameterListReply src d extra ctx pos := by
  rw [parameterList, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_choice, eval_probeParameterList (src := src) probe,
    probeParameterListReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    · simp only [ite_eq_left hk]
      rw [probeChoice_committed (probePrepend_committed probeParameterTail_committed)]
    · have miss : Doc.eval (owner := .parameter_list) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
          (tok .leftParen) = .fail .miss := by simp [tok, Doc.eval, hs, hk]
      simp only [ite_eq_right hk, choiceReply, Doc.eval_map, Doc.eval_delimited_missing_left miss]
      rfl

theorem run_incremental_parameter_list_probe (d : Nat) (on : extra .parameter_list = true)
    (probe : ctx.flags.typeProbe = true) :
    Read.run (incremental extra) src (d + 1) .parameter_list ctx pos =
      probeParameterListReply src d extra ctx pos := by
  rw [Read.incremental_step (body := parameterList) on rfl (by decide), Read.eval]
  exact eval_parameterList_probe (src := src) (extra := extra) (d := d) probe

end Spec.TypeScript.Full
