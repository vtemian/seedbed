import Spec.TypeScript.Full.ReadProbe
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.EvalMalformedToken
import Spec.TypeScript.Full.PostfixTypeEval
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def typeLeadAt (src : Read.Input) (ctx : Context) (grouped : Bool) (t : Token) : Bool :=
  (if grouped then parenthesizedTypeLead ctx t.kind else typeArgumentLead ctx t.kind) ||
    (t.kind == .minus && numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop))

def groupedLeadAt (src : Read.Input) (ctx : Context) (pos : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error _ =>
      (malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode).isSome
    | .ok t =>
      if t.kind = .leftParen then groupedLeadAt src ctx t.span.stop fuel
      else typeLeadAt src ctx true t

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos fuel : Nat} {t : Token}
  {r : Rule}

theorem groupedLead_remaining (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hp : t.kind = .leftParen) (enough : src.bytes.length - pos < fuel + 1) :
    src.bytes.length - t.span.stop < fuel := by
  obtain ⟨step, hi⟩ := Read.scan_progress (src := src) hs (by rw [hp]; decide)
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step hi) step)
    (Nat.le_of_lt_succ enough)

theorem malformedToken_none (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode = none := by
  obtain ⟨_, raw, _⟩ := Read.scan_probed (src := src) (goal := .normal)
    (mode := ctx.mode) (by decide) hs
  unfold Read.probe at raw
  obtain ⟨lo, hi⟩ := (Initial.scan_valid raw).1.1.bounds
  cases h : malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode with
  | none => rfl
  | some k =>
    obtain ⟨_, _, _, he, _⟩ := (malformedToken_iff (Nat.le_trans lo hi)).mp h
    rw [raw] at he
    contradiction

private def groupTail {r : Rule} : Body r Unit :=
  let inner : Body r Unit := .choice
    (.map (fun _ => ()) (.guard (fun ctx t => parenthesizedTypeLead ctx t.kind) (.peek .normal)))
    signedTypeStart
  .choice (.attempt inner) (.map (fun _ => ()) .malformedToken)

private theorem groupTail_ok (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (groupTail (r := r)) =
      if typeLeadAt src ctx true t then .hit () pos {} else .fail .miss := by
  have clean := malformedToken_none (src := src) hs
  by_cases hm : t.kind = .minus
  · cases hn : numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop) <;>
      cases hl : parenthesizedTypeLead ctx .minus <;>
        simp [groupTail, typeLeadAt, signedTypeStart, tok, Doc.eval, hs, clean, hm, hn, hl,
          Failure.speculate] <;> rfl
  cases hl : parenthesizedTypeLead ctx t.kind <;>
    simp [groupTail, typeLeadAt, signedTypeStart, tok, Doc.eval, hs, clean, hm, hl,
      Failure.speculate] <;> rfl

private theorem groupTail_error {e : Diagnostic}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .error e) :
    Doc.eval src.entry src.bytes call ctx pos (groupTail (r := r)) =
      if (malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode).isSome then
        .hit () pos {} else .fail .miss := by
  cases he : malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode <;>
    simp [groupTail, Doc.eval, hs, he, Failure.speculate]

private theorem gather_parens (enough : src.bytes.length - pos < fuel) :
    ∃ opens q tr, gather (fun p => Doc.eval (owner := r) src.entry src.bytes call ctx p
      (.attempt (tok .leftParen))) pos fuel = .hit opens q tr ∧
        Doc.eval src.entry src.bytes call ctx q (groupTail (r := r)) =
          if groupedLeadAt src ctx pos fuel then .hit () q {} else .fail .miss := by
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error e =>
      refine ⟨[], pos, {}, ?_, ?_⟩
      · simp [gather, tok, Doc.eval, hs, Failure.speculate]
      · rw [groupedLeadAt, hs]
        exact groupTail_error (src := src) hs
    | ok t =>
      by_cases hp : t.kind = .leftParen
      case neg =>
        refine ⟨[], pos, {}, ?_, ?_⟩
        · simp [gather, tok, Doc.eval, hs, hp, Failure.speculate]
        · simp only [groupedLeadAt, hs, ite_eq_right hp]
          exact groupTail_ok (src := src) hs
      obtain ⟨xs, q, tr, rest, result⟩ := ih (groupedLead_remaining (src := src) hs hp enough)
      have step := (Read.scan_progress (src := src) hs (by rw [hp]; decide)).1
      have read : Doc.eval (owner := r) src.entry src.bytes call ctx pos (.attempt (tok .leftParen)) =
          .hit t t.span.stop {tokens := [t]} := by simp [tok, Doc.eval, hs, hp]
      refine ⟨t :: xs, q, Derivation.append {tokens := [t]} tr, ?_, ?_⟩
      · simp only [gather, read, ite_eq_right (Nat.not_le.mpr step), rest]
      · simp only [groupedLeadAt, hs, ite_eq_left hp]
        exact result

theorem groupedTypeStart_result (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hp : t.kind = .leftParen) :
    Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := r)) =
      if groupedLeadAt src ctx t.span.stop (src.bytes.length - t.span.stop + 1)
      then .hit () pos {} else .fail .miss := by
  obtain ⟨xs, q, tr, rest, result⟩ := gather_parens (r := r) (ctx := ctx) (call := call)
    (src := src) (pos := t.span.stop) (Nat.lt_succ_self _)
  have read : Doc.eval (owner := r) src.entry src.bytes call ctx pos (tok .leftParen) =
      .hit t t.span.stop {tokens := [t]} := by simp [tok, Doc.eval, hs, hp]
  change Doc.eval (owner := r) src.entry src.bytes call ctx pos (.look (.seq (tok .leftParen)
    (.seq (.many (.attempt (tok .leftParen))) groupTail))) = _
  rw [Doc.eval, Doc.eval, read]
  dsimp only
  rw [Doc.eval, Doc.eval_many, rest]
  dsimp only
  rw [result]
  cases groupedLeadAt src ctx t.span.stop (src.bytes.length - t.span.stop + 1) <;> rfl

end Spec.TypeScript.Full
