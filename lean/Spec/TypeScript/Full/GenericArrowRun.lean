import Spec.TypeScript.Full.ArrowFollowingRun

namespace Spec.TypeScript.Full

open Initial

theorem eval_genericArrowDecision {r : Rule} {src : Source} {call : Call Value} {ctx : Context}
    {pos : Nat} :
    eval src call ctx pos (genericArrowDecision (r := r)) =
      arrowProbeReply src ctx pos true (scan src pos .normal ctx.mode) := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [genericArrowDecision, tok, eval, hs, arrowProbeReply]
  | ok left =>
    by_cases hl : left.kind = .less
    case neg => simp [genericArrowDecision, tok, eval, hs, hl, arrowProbeReply]
    cases hf : scan src left.span.stop .normal ctx.mode with
    | error =>
      simp [genericArrowDecision, tok, Form.mapWithContext, eval, hs, hl, hf,
        arrowProbeReply, genericArrowAt]
    | ok first =>
      have opened : left.kind = .less ∧ left.kind ≠ .eof := ⟨hl, by rw [hl]; decide⟩
      cases mode : (ctx.mode == .ts)
      case true =>
        simp only [genericArrowDecision, tok, Form.mapWithContext, eval, hs, ite_eq_left opened,
          hf, mode, arrowProbeReply, ↓reduceIte, ite_eq_left hl, genericArrowAt]
      simp only [genericArrowDecision, tok, Form.mapWithContext, referenceToken, eval,
        hs, ite_eq_left opened, hf, mode, arrowProbeReply, Bool.false_eq_true, ↓reduceIte,
        ite_eq_left hl, genericArrowAt]
      by_cases constant : first.kind = .kwConst
      · cases hn : scan src first.span.stop .normal ctx.mode with
        | error => simp [constant, hn]
        | ok name =>
          by_cases word : NameRole.property.accepts name.kind = true
          case neg =>
            have reserved : NameRole.ordinary.accepts .kwConst = false := by decide +kernel
            simp [constant, hn, word, reserved]
          rcases arrowFollowing_cases r src call ctx name.span.stop .kwExtends (by decide) with
            ⟨_, h, read⟩ | ⟨_, _, _, _, h, read⟩ <;>
              simp [constant, hn, word, NameRole.accepts_ne_eof word, jsxEscape, h,
                tsxArrowAfter, read]
      by_cases word : NameRole.ordinary.accepts first.kind = true
      case neg => simp [constant, word, arrowName]
      cases allowed : ctx.permitsReference first.kind
      case false =>
        simp [constant, word, NameRole.accepts_ne_eof word, jsxEscape, allowed, arrowName]
      rcases arrowFollowing_cases r src call ctx first.span.stop .kwExtends (by decide) with
        ⟨_, h, read⟩ | ⟨_, _, _, _, h, read⟩ <;>
          simp [constant, word, NameRole.accepts_ne_eof word, jsxEscape, allowed,
            arrowName, h, tsxArrowAfter, read]

end Spec.TypeScript.Full
