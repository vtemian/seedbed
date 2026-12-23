import Spec.TypeScript.Full.RelationalAssertion

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d stop fuel : Nat} {t : Token}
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

theorem assertion_progress (hs : scan src pos .normal ctx.mode = .ok t)
    (selected : operatorAssertion r t = some a)
    (hit : run (incremental extra) src d .type ctx t.span.stop = .hit ty stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have ne : t.kind ≠ .eof := by
    rw [(operatorAssertion_token selected).2]
    cases a <;> decide
  have token := scan_progress hs ne
  have right := incremental_progress (r := .type) rfl token.2 hit
  exact ⟨Nat.lt_trans token.1 right.1, right.2⟩

theorem assertion_remaining (bound : src.length - pos < fuel + 1)
    (hs : scan src pos .normal ctx.mode = .ok t)
    (selected : operatorAssertion r t = some a)
    (hit : run (incremental extra) src d .type ctx t.span.stop = .hit ty stop tr) :
    src.length - stop < fuel := by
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
        bindReply (gather (afterTypeStep src ctx call) p (src.length - p + 1)) (fun xs last =>
          .hit (fun x => xs.foldl (fun v op => op v) (f x)) last {})))
      left pos (.hit left pos {}) more =
    prependReply first
      (afterTypeRest src ctx call (mk left) q (src.length - q + 1) more) := by
  rw [bind_hit, afterTypeRest, foldBuilders]
  cases hg : gather (afterTypeStep src ctx call) q (src.length - q + 1) with
  | fail why =>
    cases why <;> first | rfl | exact False.elim (gather_committed hg)
  | hit xs last rest =>
    have bound := (gather_hit_iff.mp hg).2.bounds
    have advance := Nat.lt_of_lt_of_le lt ((Nat.le_add_right q xs.length).trans bound)
    simp only [bind_hit, prependReply, foldBuilder, ite_eq_right (Nat.not_le_of_lt advance)]
    cases more (xs.foldl (fun v op => op v) (mk left)) last <;>
      simp [prependReply, Derivation.append]

theorem operatorFallback_step (hs : scan src pos .normal ctx.mode = .ok t) :
    foldBuilder (operatorFallbackStep r src ctx (run (incremental extra) src d) pos t)
      left pos (.hit left pos {}) more =
    operatorFallback r src ctx (run (incremental extra) src d) left pos t more := by
  rw [operatorFallbackStep, operatorFallback]
  cases selected : operatorAssertion r t with
  | none => rfl
  | some a =>
    dsimp only [assertionRight]
    cases (t.flags.fixed || t.flags.braced) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hit : run (incremental extra) src d .type ctx t.span.stop with
      | fail why => cases why <;> rfl
      | hit ty q first =>
        exact foldBuilder_afterType (src := src) (ctx := ctx) (left := left) (more := more)
          (mk := fun x => a.build ctx x ty)
          (assertion_progress hs selected hit).1 (assertionTrace a pos t q first)
          (run (incremental extra) src d)

end Spec.TypeScript.Full
