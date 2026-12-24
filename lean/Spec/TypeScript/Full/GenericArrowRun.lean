import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrowFollowingRun

namespace Spec.TypeScript.Full

open Initial

theorem eval_genericArrowDecision {r : Rule} {src : Read.Input} {call : Call Value} {ctx : Context}
    {pos : Nat} :
    Doc.eval src.entry src.bytes call ctx pos (genericArrowDecision (r := r)) =
      arrowProbeReply src ctx pos true (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [genericArrowDecision, tok, Doc.eval, hs, arrowProbeReply]
  | ok left =>
    by_cases hl : left.kind = .less
    case neg => simp [genericArrowDecision, tok, Doc.eval, hs, hl, arrowProbeReply]
    cases hf : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal with
    | error =>
      simp [genericArrowDecision, tok, Form.mapWithContext, Doc.eval, hs, hl, hf,
        arrowProbeReply, genericArrowAt]
    | ok first =>
      have opened : left.kind = .less ∧ left.kind ≠ .eof := ⟨hl, by rw [hl]; decide⟩
      cases mode : (ctx.mode == .ts)
      case true =>
        simp only [genericArrowDecision, tok, Form.mapWithContext, Doc.eval, hs, ite_eq_left opened,
          hf, mode, arrowProbeReply, ↓reduceIte, ite_eq_left hl, genericArrowAt]
      simp only [genericArrowDecision, tok, Form.mapWithContext, referenceToken, Doc.eval,
        hs, ite_eq_left opened, hf, mode, arrowProbeReply, Bool.false_eq_true, ↓reduceIte,
        ite_eq_left hl, genericArrowAt]
      by_cases constant : first.kind = .kwConst
      · cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal with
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
