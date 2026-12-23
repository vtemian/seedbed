import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.GenericArrowRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

private def observedArrow (start : Nat) : Reply ArrowDecision → Reply ArrowDecision
  | .fail why => .fail why
  | .hit value _ _ => .hit value start {}

private theorem observed_probe {start : Nat} {generic : Bool} {item : ScanResult} :
    observedArrow start (arrowProbeReply src ctx pos generic item) =
      arrowProbeReply src ctx start generic item := by
  cases item with
  | error => rfl
  | ok left =>
    simp only [arrowProbeReply]
    by_cases valid : left.kind = (if generic then .less else .leftParen)
    · simp only [ite_eq_left valid]
      cases (if generic then genericArrowAt src ctx left.span.stop
        else parenArrowAt src ctx left.span.stop) <;> rfl
    · simp only [ite_eq_right valid]
      rfl

private theorem eval_asyncProbe (probe : Body .arrow_function ArrowDecision) :
    eval src call ctx pos (.observe (.map (fun (_, _, decision) => decision)
      (.seq (tok .kwAsync) (.seq (.guard (fun _ t => !t.precedingLineBreak)
        (.peek .normal)) probe)))) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .kwAsync then
          match scan src t.span.stop .normal ctx.mode with
          | .error e => .fail (.lexical e)
          | .ok left =>
            if left.precedingLineBreak then .fail .miss
            else observedArrow pos (eval src call ctx t.span.stop probe)
        else .fail .miss := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [tok, eval, hs]
  | ok t =>
    by_cases hk : t.kind = .kwAsync
    case neg => simp [tok, eval, hs, hk]
    cases hn : scan src t.span.stop .normal ctx.mode with
    | error => simp [tok, eval, hs, hk, hn]
    | ok left =>
      cases line : left.precedingLineBreak
      case true => simp [tok, eval, hs, hk, hn, line]
      cases h : eval src call ctx t.span.stop probe <;>
        simp [tok, eval, hs, hk, hn, line, h, observedArrow]

theorem eval_arrowDecision (isAsync generic : Bool) :
    eval src call ctx pos (arrowDecision isAsync generic) =
      arrowDecisionReply src ctx pos isAsync generic := by
  have direct (p : Nat) : eval (owner := .arrow_function) src call ctx p
      (if generic then genericArrowDecision else parenArrowDecision) =
      arrowProbeReply src ctx p generic (scan src p .normal ctx.mode) := by
    cases generic
    · exact eval_parenArrowDecision
    · exact eval_genericArrowDecision
  cases isAsync
  case false => exact direct pos
  simp only [arrowDecision, arrowDecisionReply, ↓reduceIte, eval_asyncProbe, direct, observed_probe]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    cases scan src t.span.stop .normal ctx.mode <;> rfl

theorem arrowDecision_hit {isAsync generic : Bool} {decision : ArrowDecision} {stop tr}
    (hit : eval src call ctx pos (arrowDecision isAsync generic) = .hit decision stop tr) :
    stop = pos ∧ tr = {} := by
  cases isAsync <;> cases generic <;> exact (observe_hit_iff.mp hit).2

end Spec.TypeScript.Full
