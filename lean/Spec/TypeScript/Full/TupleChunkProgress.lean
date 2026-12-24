import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamedEntryRun
import Spec.TypeScript.Full.CommaAfterRun
import Spec.TypeScript.Full.TupleItemRun
import Spec.TypeScript.Repeated

namespace Spec.TypeScript.Full

open Initial

def TupleProgress (src : Source) {α : Type} (step : Nat → Reply α) : Prop :=
  ∀ {p x q first}, p ≤ src.length → step p = .hit x q first → p < q ∧ q ≤ src.length

variable {src : Source} {ctx : Context} {pos stop fuel : Nat} {xs : List Node} {tr : Derivation}
  {child : Nat → Reply Node}

theorem tupleElementProgress {src : Read.Input} {extra : Rule → Bool} {d : Nat} :
    ArrayProgress src (Read.run (incremental extra) src d .tuple_element ctx) := by
  intro p v q first valid hit
  exact Read.incremental_progress (r := .tuple_element) rfl valid hit

theorem tupleNextProgress {src : Read.Input} (growth : ArrayProgress src child) :
    TupleProgress src (tupleNext src ctx child) := by
  intro p n q first valid hit
  unfold tupleNext tupleOne at hit
  split at hit
  · split at hit <;> first | contradiction | exact growth valid hit
  · contradiction

private theorem nextBounds {src : Read.Input} (growth : ArrayProgress src child) (valid : pos ≤ src.bytes.length)
    (steps : Repeated (tupleNext src ctx child) pos xs stop tr) :
    pos ≤ stop ∧ stop ≤ src.bytes.length := by
  induction steps with
  | stop => exact ⟨Nat.le_refl _, valid⟩
  | next hit lt _ ih =>
    have bounds := ih (tupleNextProgress growth valid hit).2
    exact ⟨Nat.le_trans (Nat.le_of_lt lt) bounds.1, bounds.2⟩

theorem tupleChunk_bounds {src : Read.Input} (growth : ArrayProgress src child) (valid : pos ≤ src.bytes.length)
    (hit : tupleChunk src ctx child pos = .hit xs stop tr) : pos ≤ stop ∧ stop ≤ src.bytes.length := by
  unfold tupleChunk at hit
  split at hit
  · cases hit; exact ⟨Nat.le_refl _, valid⟩
  · split at hit
    · contradiction
    next value q first one =>
      have step : pos < q ∧ q ≤ src.bytes.length := by
        unfold tupleOne at one
        split at one <;> first | contradiction | exact growth valid one
      split at hit
      · contradiction
      next values last rest hg =>
        cases hit
        have bounds := nextBounds growth step.2 (gather_hit_iff.mp hg).2
        exact ⟨Nat.le_trans (Nat.le_of_lt step.1) bounds.1, bounds.2⟩

def tuplePair (src : Read.Input) (ctx : Context) (child : Nat → Reply Node) (pos : Nat) :
    Reply (Token × List Node) :=
  match Read.namedCommaToken src ctx pos with
  | .fail why => .fail why
  | .hit token q first =>
    match tupleChunk src ctx child q with
    | .fail why => .fail why
    | .hit vs next rest => .hit (token, vs) next (first.append rest)

theorem tuplePairProgress {src : Read.Input} (growth : ArrayProgress src child) :
    TupleProgress src (tuplePair src ctx child) := by
  intro p pair q first _ hit
  unfold tuplePair at hit
  split at hit
  · contradiction
  next t cursor before comma =>
    split at hit
    · contradiction
    next values last rest body =>
      cases hit
      have step := Read.namedCommaToken_progress comma
      have bounds := tupleChunk_bounds growth step.2 body
      exact ⟨Nat.lt_of_lt_of_le step.1 bounds.1, bounds.2⟩

theorem tupleGather_rebase {α : Type} {step : Nat → Reply α}
    (progress : TupleProgress src step) (valid : pos ≤ src.length)
    (enough : src.length - pos < fuel) :
    gather step pos fuel = gather step pos (src.length - pos + 1) := by
  suffices ∀ more, src.length - pos < more → gather step pos fuel = gather step pos more from
    this _ (Nat.lt_succ_self _)
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    intro more large
    cases more with
    | zero => exact False.elim (Nat.not_lt_zero _ large)
    | succ more =>
      rw [gather, gather]
      cases h : step pos with
      | fail why => cases why <;> rfl
      | hit x q first =>
        have range := progress valid h
        have lt := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le range.1 range.2) range.1
        dsimp only
        rw [ih (pos := q) range.2 (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))
          more (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ large))]

end Spec.TypeScript.Full
