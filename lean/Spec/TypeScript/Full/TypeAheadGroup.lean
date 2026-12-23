import Spec.TypeScript.EvalMalformedToken
import Spec.TypeScript.Full.PostfixTypeEval
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def typeLeadAt (src : Source) (ctx : Context) (grouped : Bool) (t : Token) : Bool :=
  (if grouped then parenthesizedTypeLead ctx t.kind else typeArgumentLead ctx t.kind) ||
    (t.kind == .minus && numberAhead src t.span.stop)

def groupedLeadAt (src : Source) (ctx : Context) (pos : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match scan src pos .normal ctx.mode with
    | .error _ => (malformedToken src pos ctx.mode).isSome
    | .ok t =>
      if t.kind = .leftParen then groupedLeadAt src ctx t.span.stop fuel
      else typeLeadAt src ctx true t

variable {src : Source} {call : Call Value} {ctx : Context} {pos fuel : Nat} {t : Token}
  {r : Rule}

theorem groupedLead_remaining (hs : scan src pos .normal ctx.mode = .ok t)
    (hp : t.kind = .leftParen) (enough : src.length - pos < fuel + 1) :
    src.length - t.span.stop < fuel := by
  obtain ⟨step, hi⟩ := scan_progress hs (by rw [hp]; decide)
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step hi) step)
    (Nat.le_of_lt_succ enough)

theorem malformedToken_none (hs : scan src pos .normal ctx.mode = .ok t) :
    malformedToken src pos ctx.mode = none := by
  obtain ⟨lo, hi⟩ := (scan_valid hs).1.1.bounds
  cases h : malformedToken src pos ctx.mode with
  | none => rfl
  | some k =>
    obtain ⟨_, _, _, he, _⟩ := (malformedToken_iff (Nat.le_trans lo hi)).mp h
    rw [hs] at he
    contradiction

private def groupTail {r : Rule} : Body r Unit :=
  let inner : Body r Unit := .choice
    (.map (fun _ => ()) (.guard (fun ctx t => parenthesizedTypeLead ctx t.kind) (.peek .normal)))
    signedTypeStart
  .choice (.attempt inner) (.map (fun _ => ()) .malformedToken)

private theorem groupTail_ok (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (groupTail (r := r)) =
      if typeLeadAt src ctx true t then .hit () pos {} else .fail .miss := by
  have clean := malformedToken_none hs
  by_cases hm : t.kind = .minus
  · cases hn : numberAhead src t.span.stop <;> cases hl : parenthesizedTypeLead ctx .minus <;>
      simp [groupTail, typeLeadAt, signedTypeStart, tok, eval, hs, clean, hm, hn, hl,
        Failure.speculate] <;> rfl
  cases hl : parenthesizedTypeLead ctx t.kind <;>
    simp [groupTail, typeLeadAt, signedTypeStart, tok, eval, hs, clean, hm, hl,
      Failure.speculate] <;> rfl

private theorem groupTail_error {e : Diagnostic}
    (hs : scan src pos .normal ctx.mode = .error e) :
    eval src call ctx pos (groupTail (r := r)) =
      if (malformedToken src pos ctx.mode).isSome then .hit () pos {} else .fail .miss := by
  cases he : malformedToken src pos ctx.mode <;>
    simp [groupTail, eval, hs, he, Failure.speculate]

private theorem gather_parens (enough : src.length - pos < fuel) :
    ∃ opens q tr, gather (fun p => eval (owner := r) src call ctx p
      (.attempt (tok .leftParen))) pos fuel = .hit opens q tr ∧
        eval src call ctx q (groupTail (r := r)) =
          if groupedLeadAt src ctx pos fuel then .hit () q {} else .fail .miss := by
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    cases hs : scan src pos .normal ctx.mode with
    | error e =>
      refine ⟨[], pos, {}, ?_, ?_⟩
      · simp [gather, tok, eval, hs, Failure.speculate]
      · rw [groupedLeadAt, hs]
        exact groupTail_error hs
    | ok t =>
      by_cases hp : t.kind = .leftParen
      case neg =>
        refine ⟨[], pos, {}, ?_, ?_⟩
        · simp [gather, tok, eval, hs, hp, Failure.speculate]
        · simp only [groupedLeadAt, hs, ite_eq_right hp]
          exact groupTail_ok hs
      obtain ⟨xs, q, tr, rest, result⟩ := ih (groupedLead_remaining hs hp enough)
      have step := (scan_progress hs (by rw [hp]; decide)).1
      have read : eval (owner := r) src call ctx pos (.attempt (tok .leftParen)) =
          .hit t t.span.stop {tokens := [t]} := by simp [tok, eval, hs, hp]
      refine ⟨t :: xs, q, Derivation.append {tokens := [t]} tr, ?_, ?_⟩
      · simp only [gather, read, ite_eq_right (Nat.not_le.mpr step), rest]
      · simp only [groupedLeadAt, hs, ite_eq_left hp]
        exact result

theorem groupedTypeStart_result (hs : scan src pos .normal ctx.mode = .ok t)
    (hp : t.kind = .leftParen) :
    eval src call ctx pos (groupedTypeStart (r := r)) =
      if groupedLeadAt src ctx t.span.stop (src.length - t.span.stop + 1)
      then .hit () pos {} else .fail .miss := by
  obtain ⟨xs, q, tr, rest, result⟩ := gather_parens (r := r) (ctx := ctx) (call := call)
    (src := src) (pos := t.span.stop) (Nat.lt_succ_self _)
  have read : eval (owner := r) src call ctx pos (tok .leftParen) =
      .hit t t.span.stop {tokens := [t]} := by simp [tok, eval, hs, hp]
  change eval (owner := r) src call ctx pos (.look (.seq (tok .leftParen)
    (.seq (.many (.attempt (tok .leftParen))) groupTail))) = _
  rw [eval, eval, read]
  dsimp only
  rw [eval, eval_many, rest]
  dsimp only
  rw [result]
  cases groupedLeadAt src ctx t.span.stop (src.length - t.span.stop + 1) <;> rfl

end Spec.TypeScript.Full
