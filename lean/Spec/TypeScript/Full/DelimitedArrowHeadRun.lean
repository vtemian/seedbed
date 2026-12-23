import Spec.TypeScript.Full.DelimitedArrowIssue

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d q stop : Nat} {inner tr : Derivation}
  {isAsync generic : Bool} {v : ArrowDecision} {extra : Rule → Bool}

private theorem eval_delimited_after {first left : Token} {mods : Option (Items Node)}
    (disabled : extra (delimitedTarget generic) = false)
    (start : scan src pos .normal ctx.mode = .ok first)
    (seen : eval src (run (incremental extra) src d) ctx pos (arrowModifiers isAsync) =
      .hit mods q inner)
    (opening : scan src q .normal ctx.mode = .ok left)
    (kind : left.kind = (if generic then .less else .leftParen)) :
    eval src (run (incremental extra) src d) ctx pos (delimitedArrowHead isAsync generic) =
      .fail (if d = 0 then .exhausted else .pending (delimitedTarget generic)) := by
  cases generic with
  | true =>
    change extra .generic_arrow_head = false at disabled
    have blocked : run (incremental extra) src d .generic_arrow_head ctx q =
        .fail (if d = 0 then .exhausted else .pending .generic_arrow_head) := by
      rw [run, incremental_pending rfl disabled]
      cases d <;> rfl
    simp [delimitedArrowHead, eval, start, seen, blocked, delimitedTarget]
  | false =>
    change extra .parenthesized_head = false at disabled
    have blocked : run (incremental extra) src d .parenthesized_head
        (ctx.enter (.parameters (if isAsync then .asyncFunction else .ordinary))) q =
        .fail (if d = 0 then .exhausted else .pending .parenthesized_head) := by
      rw [run, incremental_pending rfl disabled]
      cases d <;> rfl
    change left.kind = .leftParen at kind
    simp [delimitedArrowHead, eval, start, seen, signatureDelimiter, opening, kind,
      blocked, delimitedTarget]

private theorem eval_async_keyword (d : Nat) :
    run (incremental extra) src (d + 1) .async_arrow_head ctx pos =
      asyncArrowHeadReply src ctx pos := by
  rw [run, incremental_available rfl]
  exact run_async_arrow_head d

theorem eval_disabledArrowHead (disabled : extra (delimitedTarget generic) = false)
    (hit : arrowDecisionReply src ctx pos isAsync generic = .hit v stop tr) :
    eval src (run (incremental extra) src d) ctx pos (delimitedArrowHead isAsync generic) =
      .fail (delimitedHeadIssue src ctx pos d isAsync generic) := by
  cases isAsync with
  | false =>
    change arrowProbeReply src ctx pos generic (scan src pos .normal ctx.mode) = _ at hit
    obtain ⟨left, hs, kind⟩ := arrowProbe_opener hit
    have seen : eval src (run (incremental extra) src d) ctx pos (arrowModifiers false) =
        .hit none pos {} := rfl
    exact eval_delimited_after (generic := generic) disabled hs seen hs kind
  | true =>
    obtain ⟨kw, left, hs, hk, hn, line, kind⟩ := asyncArrow_opener hit
    cases d with
    | zero =>
      simp [delimitedArrowHead, arrowModifiers, eval, hs, run, delimitedHeadIssue]
    | succ d =>
      have read := eval_async_keyword (extra := extra) (src := src) (ctx := ctx) (pos := pos) d
      by_cases bad : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
      · simp only [delimitedHeadIssue, Nat.succ_ne_zero, ↓reduceIte, delimitedArrowHead,
          arrowModifiers, eval, hs, read, asyncArrowHeadReply, ite_eq_left hk, ite_eq_left bad]
      have seen : ∃ mods trail, eval src (run (incremental extra) src (d + 1)) ctx pos
          (arrowModifiers true) = .hit mods kw.span.stop trail := by
        simp only [arrowModifiers, ↓reduceIte, eval, read, asyncArrowHeadReply, hs,
          ite_eq_left hk, ite_eq_right bad, hn, line, Bool.false_eq_true]
        exact ⟨_, _, rfl⟩
      obtain ⟨_, _, result⟩ := seen
      simp only [delimitedHeadIssue, Nat.succ_ne_zero, ↓reduceIte, hs, ite_eq_right bad]
      exact eval_delimited_after (generic := generic) disabled hs result hn kind

theorem eval_delimitedArrowHead (parens : extra .parenthesized_head = false)
    (types : extra .generic_arrow_head = false)
    (hit : arrowDecisionReply src ctx pos isAsync generic = .hit v stop tr) :
    eval src (run (incremental extra) src d) ctx pos (delimitedArrowHead isAsync generic) =
      .fail (delimitedHeadIssue src ctx pos d isAsync generic) := by
  refine eval_disabledArrowHead ?_ hit
  cases generic
  · exact parens
  · exact types

end Spec.TypeScript.Full
