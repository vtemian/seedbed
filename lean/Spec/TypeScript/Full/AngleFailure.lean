import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def anglePending (d : Nat) : Failure :=
  if d = 0 then .exhausted else .pending .type_argument

def angleRead (src : Source) (ctx : Context) (d pos : Nat) : Except Failure Token :=
  if ctx.flags.typeProbe then
    match scan src pos .normal ctx.mode with
    | .error e => .error (.lexical e)
    | .ok t => if t.kind = .comma then .ok t else .error (anglePending d)
  else .error (anglePending d)

def angleFailure (src : Source) (ctx : Context) (d pos : Nat) : Nat → Failure
  | 0 => .noProgress
  | fuel + 1 =>
    match angleRead src ctx d pos with
    | .error why => why
    | .ok comma => angleFailure src ctx d comma.span.stop fuel

def angleEntry (src : Source) (ctx : Context) (d pos : Nat) : Failure :=
  match scan src pos .typeDelimiter ctx.mode with
  | .error e => .lexical e
  | .ok left =>
    if left.kind = .less then
      angleFailure src ctx d left.span.stop (src.length - left.span.stop + 1)
    else .miss

variable {src : Source} {ctx : Context} {pos d fuel : Nat} {t : Token} {why : Failure}
  {extra : Rule → Bool}

theorem anglePending_speculate : (anglePending d).speculate = anglePending d := by
  cases d <;> rfl

theorem anglePending_run (off : extra .type_argument = false) :
    run (incremental extra) src d .type_argument ctx pos = .fail (anglePending d) := by
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

theorem angleRead_ok (hit : angleRead src ctx d pos = .ok t) :
    ctx.flags.typeProbe = true ∧ scan src pos .normal ctx.mode = .ok t ∧ t.kind = .comma := by
  unfold angleRead at hit
  split at hit
  next probe =>
    split at hit
    · contradiction
    next token hs =>
      split at hit
      next comma => cases hit; exact ⟨probe, hs, comma⟩
      · contradiction
  · contradiction

theorem angleRead_progress (hit : angleRead src ctx d pos = .ok t) :
    pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  obtain ⟨_, hs, hk⟩ := angleRead_ok hit
  exact scan_progress hs (by rw [hk]; decide)

theorem angleRead_remaining (hit : angleRead src ctx d pos = .ok t)
    (enough : src.length - pos < fuel + 1) : src.length - t.span.stop < fuel := by
  obtain ⟨step, hi⟩ := angleRead_progress hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step hi) step)
    (Nat.le_of_lt_succ enough)

theorem angleRead_error (fail : angleRead src ctx d pos = .error why) :
    why = anglePending d ∨ ∃ e, why = .lexical e := by
  unfold angleRead at fail
  split at fail
  · split at fail
    · cases fail; exact .inr ⟨_, rfl⟩
    split at fail
    · contradiction
    · cases fail; exact .inl rfl
  · cases fail; exact .inl rfl

theorem angleFailure_outcome (enough : src.length - pos < fuel) :
    angleFailure src ctx d pos fuel = anglePending d ∨
      ∃ e, angleFailure src ctx d pos fuel = .lexical e := by
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    rw [angleFailure]
    cases h : angleRead src ctx d pos with
    | error => exact angleRead_error h
    | ok => exact ih (angleRead_remaining h enough)

theorem angleFailure_committed (enough : src.length - pos < fuel) :
    angleFailure src ctx d pos fuel ≠ .miss := by
  rcases angleFailure_outcome (ctx := ctx) (d := d) enough with h | ⟨_, h⟩
  · rw [h]; cases d <;> simp [anglePending]
  · rw [h]; simp

theorem angleFailure_rebase (enough : src.length - pos < fuel) :
    angleFailure src ctx d pos fuel = angleFailure src ctx d pos (src.length - pos + 1) := by
  suffices ∀ more, src.length - pos < more →
      angleFailure src ctx d pos fuel = angleFailure src ctx d pos more from
    this _ (Nat.lt_succ_self _)
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    intro more large
    cases more with
    | zero => exact False.elim (Nat.not_lt_zero _ large)
    | succ more =>
      rw [angleFailure, angleFailure]
      cases h : angleRead src ctx d pos with
      | error => rfl
      | ok => exact ih (angleRead_remaining h enough) more (angleRead_remaining h large)

theorem angleFailure_step :
    angleFailure src ctx d pos (src.length - pos + 1) =
      match angleRead src ctx d pos with
      | .error why => why
      | .ok t => angleFailure src ctx d t.span.stop (src.length - t.span.stop + 1) := by
  rw [angleFailure]
  cases h : angleRead src ctx d pos with
  | error => rfl
  | ok => exact angleFailure_rebase (angleRead_remaining h (Nat.lt_succ_self _))

end Spec.TypeScript.Full
