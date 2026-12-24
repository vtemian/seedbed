import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.RelationalAssertion

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos d stop fuel : Nat} {t : Token}
  {extra : Rule → Bool} {r : Rule} {a : Assertion} {ty left : Node} {tr : Derivation}
  {more : Node → Nat → Reply Node}

theorem operatorAssertion_token (selected : operatorAssertion r t = some a) :
    r = .relational ∧ t.kind = a.token := by
  unfold operatorAssertion at selected
  split at selected
  next owner =>
    split at selected
    · contradiction
    split at selected
    next kw =>
      cases selected
      exact ⟨owner, kw⟩
    split at selected
    next kw =>
      cases selected
      exact ⟨owner, kw⟩
    · contradiction
  · contradiction

theorem assertion_progress (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (selected : operatorAssertion r t = some a)
    (hit : Read.run (incremental extra) src d .type ctx t.span.stop = .hit ty stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  have ne : t.kind ≠ .eof := by
    rw [(operatorAssertion_token selected).2]
    cases a <;> decide
  have token := Read.scan_progress (src := src) hs ne
  have right := Read.incremental_progress (r := .type) rfl token.2 hit
  exact ⟨Nat.lt_trans token.1 right.1, right.2⟩

theorem assertion_remaining (bound : src.bytes.length - pos < fuel + 1)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (selected : operatorAssertion r t = some a)
    (hit : Read.run (incremental extra) src d .type ctx t.span.stop = .hit ty stop tr) :
    src.bytes.length - stop < fuel := by
  obtain ⟨lt, le⟩ := assertion_progress hs selected hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

private theorem bind_hit {α β : Type} (x : α) (p : Nat) (first : Derivation)
    (next : α → Nat → Reply β) :
    bindReply (.hit x p first) next = prependReply first (next x p) := by
  rw [bindReply]
  cases next x p <;> rfl

private theorem foldBuilder_afterType {mk : Node → Node} {q : Nat}
    (lt : pos < q) (first : Derivation) (call : Call Value) :
    foldBuilder
      (bindReply (.hit mk q first) (fun f p =>
        bindReply (gather (afterTypeStep src ctx call) p (src.bytes.length - p + 1)) (fun xs last =>
          .hit (fun x => xs.foldl (fun v op => op v) (f x)) last {})))
      left pos (.hit left pos {}) more =
    prependReply first
      (afterTypeRest src ctx call (mk left) q (src.bytes.length - q + 1) more) := by
  rw [bind_hit, afterTypeRest, foldBuilders]
  cases hg : gather (afterTypeStep src ctx call) q (src.bytes.length - q + 1) with
  | fail why =>
    cases why <;> first | rfl | exact False.elim (gather_committed hg)
  | hit xs last rest =>
    have bound := (gather_hit_iff.mp hg).2.bounds
    have advance := Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_add_right q xs.length) bound)
    simp only [bind_hit, prependReply, foldBuilder, ite_eq_right (Nat.not_le_of_lt advance)]
    cases more (xs.foldl (fun v op => op v) (mk left)) last <;>
      simp [Derivation.append]

theorem operatorFallback_step (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    foldBuilder (operatorFallbackStep r src ctx (Read.run (incremental extra) src d) pos t)
      left pos (.hit left pos {}) more =
    operatorFallback r src ctx (Read.run (incremental extra) src d) left pos t more := by
  rw [operatorFallbackStep, operatorFallback]
  cases selected : operatorAssertion r t with
  | none => rfl
  | some a =>
    dsimp only [assertionRight]
    cases (t.flags.fixed || t.flags.braced) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hit : Read.run (incremental extra) src d .type ctx t.span.stop with
      | fail why => cases why <;> rfl
      | hit ty q first =>
        exact foldBuilder_afterType (src := src) (ctx := ctx) (left := left) (more := more)
          (mk := fun x => a.build ctx x ty)
          (assertion_progress hs selected hit).1 (assertionTrace a pos t q first)
          (Read.run (incremental extra) src d)

end Spec.TypeScript.Full
