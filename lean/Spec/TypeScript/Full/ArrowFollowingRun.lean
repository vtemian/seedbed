import Spec.TypeScript.Full.ArrowDecisionRead

namespace Spec.TypeScript.Full

open Initial

theorem arrowFollowing_cases (r : Rule) (src : Source) (call : Call Value) (ctx : Context)
    (pos : Nat) (marker : TokenKind) (ne : marker ≠ .eof) :
    (∃ e, eval src call ctx pos (arrowFollowing (r := r) marker) = .fail (.lexical e) ∧
      arrowFollowingTokens src ctx pos marker = .error e) ∨
    ∃ t rest stop tr, eval src call ctx pos (arrowFollowing (r := r) marker) =
      .hit (t, rest) stop tr ∧ arrowFollowingTokens src ctx pos marker = .ok (t.kind, rest) := by
  cases hs : scan src pos .normal ctx.mode with
  | error e =>
    refine .inl ⟨e, ?_, ?_⟩
    · simp [arrowFollowing, eval, hs]
    · simp [arrowFollowingTokens, hs]
  | ok next =>
    by_cases hk : next.kind = marker
    case neg =>
      refine .inr ⟨next, none, pos, {}, ?_, ?_⟩
      · simp [arrowFollowing, eval, hs, hk]
      · simp [arrowFollowingTokens, hs, hk]
    cases hn : scan src next.span.stop .normal ctx.mode with
    | error e =>
      refine .inl ⟨e, ?_, ?_⟩
      · simp [arrowFollowing, tok, eval, hs, hk, ne, hn]
      · simp [arrowFollowingTokens, hs, hk, hn]
    | ok after =>
      refine .inr ⟨next, some after.kind, next.span.stop, ⟨[next], []⟩, ?_, ?_⟩
      · simp [arrowFollowing, tok, eval, hs, hk, ne, hn, Derivation.append]
      · simp [arrowFollowingTokens, hs, hk, hn]

theorem eval_parenArrowDecision {r : Rule} {src : Source} {call : Call Value} {ctx : Context}
    {pos : Nat} :
    eval src call ctx pos (parenArrowDecision (r := r)) =
      arrowProbeReply src ctx pos false (scan src pos .normal ctx.mode) := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [parenArrowDecision, tok, eval, hs, arrowProbeReply]
  | ok left =>
    by_cases hl : left.kind = .leftParen
    case neg => simp [parenArrowDecision, tok, eval, hs, hl, arrowProbeReply]
    cases hf : scan src left.span.stop .normal ctx.mode with
    | error =>
      simp [parenArrowDecision, tok, eval, hs, hl, hf, arrowProbeReply, parenArrowAt]
    | ok first =>
      by_cases empty : first.kind = .rightParen
      · cases hn : scan src first.span.stop .normal ctx.mode <;>
          simp [parenArrowDecision, tok, eval, hs, hl, hf, empty, hn, arrowProbeReply, parenArrowAt]
      by_cases name : NameRole.property.accepts first.kind = true
      case neg =>
        simp [parenArrowDecision, tok, Form.mapWithContext, eval, hs, hl, hf, empty, name,
          arrowProbeReply, parenArrowAt]
        cases first.kind <;> rfl
      rcases arrowFollowing_cases r src call ctx first.span.stop .question (by decide) with
        ⟨_, h, read⟩ | ⟨_, _, _, _, h, read⟩ <;>
          simp [parenArrowDecision, tok, Form.mapWithContext, eval, hs, hl, hf, empty, name,
            NameRole.accepts_ne_eof name, jsxEscape, h, read, arrowProbeReply, parenArrowAt]

end Spec.TypeScript.Full
