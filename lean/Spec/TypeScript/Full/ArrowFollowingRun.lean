import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrowDecisionRead

namespace Spec.TypeScript.Full

open Initial

theorem arrowFollowing_cases (r : Rule) (src : Read.Input) (call : Call Value) (ctx : Context)
    (pos : Nat) (marker : TokenKind) (ne : marker ≠ .eof) :
    (∃ e, Doc.eval src.entry src.bytes call ctx pos (arrowFollowing (r := r) marker) = .fail (.lexical e) ∧
      arrowFollowingTokens src ctx pos marker = .error e) ∨
    ∃ t rest stop tr, Doc.eval src.entry src.bytes call ctx pos (arrowFollowing (r := r) marker) =
      .hit (t, rest) stop tr ∧ arrowFollowingTokens src ctx pos marker = .ok (t.kind, rest) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error e =>
    refine .inl ⟨e, ?_, ?_⟩
    · simp [arrowFollowing, Doc.eval, hs]
    · simp [arrowFollowingTokens, hs]
  | ok next =>
    by_cases hk : next.kind = marker
    case neg =>
      refine .inr ⟨next, none, pos, {}, ?_, ?_⟩
      · simp [arrowFollowing, Doc.eval, hs, hk]
      · simp [arrowFollowingTokens, hs, hk]
    cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next.span.stop .normal with
    | error e =>
      refine .inl ⟨e, ?_, ?_⟩
      · simp [arrowFollowing, tok, Doc.eval, hs, hk, ne, hn]
      · simp [arrowFollowingTokens, hs, hk, hn]
    | ok after =>
      refine .inr ⟨next, some after.kind, next.span.stop, ⟨[next], []⟩, ?_, ?_⟩
      · simp [arrowFollowing, tok, Doc.eval, hs, hk, ne, hn, Derivation.append]
      · simp [arrowFollowingTokens, hs, hk, hn]

theorem eval_parenArrowDecision {r : Rule} {src : Read.Input} {call : Call Value} {ctx : Context}
    {pos : Nat} :
    Doc.eval src.entry src.bytes call ctx pos (parenArrowDecision (r := r)) =
      arrowProbeReply src ctx pos false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [parenArrowDecision, tok, Doc.eval, hs, arrowProbeReply]
  | ok left =>
    by_cases hl : left.kind = .leftParen
    case neg => simp [parenArrowDecision, tok, Doc.eval, hs, hl, arrowProbeReply]
    cases hf : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal with
    | error =>
      simp [parenArrowDecision, tok, Doc.eval, hs, hl, hf, arrowProbeReply, parenArrowAt]
    | ok first =>
      by_cases empty : first.kind = .rightParen
      · cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal <;>
          simp [parenArrowDecision, tok, Doc.eval, hs, hl, hf, empty, hn, arrowProbeReply, parenArrowAt]
      by_cases name : NameRole.property.accepts first.kind = true
      case neg =>
        simp [parenArrowDecision, tok, Form.mapWithContext, Doc.eval, hs, hl, hf, empty, name,
          arrowProbeReply, parenArrowAt]
        cases first.kind <;> rfl
      rcases arrowFollowing_cases r src call ctx first.span.stop .question (by decide) with
        ⟨_, h, read⟩ | ⟨_, _, _, _, h, read⟩ <;>
          simp [parenArrowDecision, tok, Form.mapWithContext, Doc.eval, hs, hl, hf, empty, name,
            NameRole.accepts_ne_eof name, jsxEscape, h, read, arrowProbeReply, parenArrowAt]

end Spec.TypeScript.Full
