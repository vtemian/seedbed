import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.GenericArrowRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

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
    Doc.eval src.entry src.bytes call ctx pos (.observe (.map (fun (_, _, decision) => decision)
      (.seq (tok .kwAsync) (.seq (.guard (fun _ t => !t.precedingLineBreak)
        (.peek .normal)) probe)))) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .kwAsync then
          match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
          | .error e => .fail (.lexical e)
          | .ok left =>
            if left.precedingLineBreak then .fail .miss
            else observedArrow pos (Doc.eval src.entry src.bytes call ctx t.span.stop probe)
        else .fail .miss := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [tok, Doc.eval, hs]
  | ok t =>
    by_cases hk : t.kind = .kwAsync
    case neg => simp [tok, Doc.eval, hs, hk]
    cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => simp [tok, Doc.eval, hs, hk, hn]
    | ok left =>
      cases line : left.precedingLineBreak
      case true => simp [tok, Doc.eval, hs, hk, hn, line]
      cases h : Doc.eval src.entry src.bytes call ctx t.span.stop probe <;>
        simp [tok, Doc.eval, hs, hk, hn, line, h, observedArrow]

theorem eval_arrowDecision (isAsync generic : Bool) :
    Doc.eval src.entry src.bytes call ctx pos (arrowDecision isAsync generic) =
      arrowDecisionReply src ctx pos isAsync generic := by
  have direct (p : Nat) : Doc.eval (owner := .arrow_function) src.entry src.bytes call ctx p
      (if generic then genericArrowDecision else parenArrowDecision) =
      arrowProbeReply src ctx p generic (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal) := by
    cases generic
    · exact eval_parenArrowDecision (src := src)
    · exact eval_genericArrowDecision (src := src)
  cases isAsync
  case false => exact direct pos
  simp only [arrowDecision, arrowDecisionReply, ↓reduceIte, eval_asyncProbe (src := src), direct, observed_probe]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal <;> rfl

theorem arrowDecision_hit {isAsync generic : Bool} {decision : ArrowDecision} {stop tr}
    (hit : Doc.eval src.entry src.bytes call ctx pos (arrowDecision isAsync generic) = .hit decision stop tr) :
    stop = pos ∧ tr = {} := by
  cases isAsync <;> cases generic <;> exact (Doc.observe_hit_iff.mp hit).2

end Spec.TypeScript.Full
