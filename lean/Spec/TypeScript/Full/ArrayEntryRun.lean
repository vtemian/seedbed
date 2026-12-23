import Spec.TypeScript.Full.ArrayEval
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

abbrev ArrayPart := Node × Option Bool

def arrayEntryReply (src : Source) (mode : Mode) (item : Reply Node) : Reply ArrayPart :=
  match item with
  | .fail why => .fail why
  | .hit value next first =>
    if value.kind = .omittedExpression then .hit (value, none) next first
    else
      match scan src next .normal mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .comma then
          .hit (value, some true) t.span.stop (first.append {tokens := [t]})
        else if t.kind = .rightBracket then .hit (value, some false) next first
        else .fail (.syntaxError next)

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop fuel : Nat}
  {tr : Derivation} {mode : Mode} {element : Nat → Reply Node} {part : ArrayPart}

theorem eval_arrayEntry {r : Rule} (item : Body r Node) :
    eval src call ctx pos (arrayEntry item) =
      arrayEntryReply src ctx.mode (eval src call ctx pos item) := by
  rw [arrayEntry, eval]
  unfold arrayEntryReply
  cases eval src call ctx pos item with
  | fail => rfl
  | hit v q first =>
    by_cases ho : v.kind = .omittedExpression
    · simp [ho]
    simp only [arraySeparator, tok, eval]
    cases scan src q .normal ctx.mode with
    | error => simp [ho]
    | ok t =>
      by_cases hc : t.kind = .comma
      · simp [ho, hc]
      by_cases hr : t.kind = .rightBracket <;>
        simp [ho, hc, hr, Failure.speculate, Derivation.append]

def ArrayProgress (src : Source) (element : Nat → Reply Node) : Prop :=
  ∀ {p value q first}, p ≤ src.length → element p = .hit value q first →
    p < q ∧ q ≤ src.length

theorem bindingElementsProgress {extra : Rule → Bool} {d : Nat} :
    ArrayProgress src (run (incremental extra) src d .binding_element ctx) := by
  intro p v q first valid hit
  exact incremental_progress (r := .binding_element) rfl valid hit

theorem arrayEntry_progress (progress : ArrayProgress src element) (valid : pos ≤ src.length)
    (hit : arrayEntryReply src mode (element pos) = .hit part stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold arrayEntryReply at hit
  split at hit
  · contradiction
  next v q first he =>
    have step := progress valid he
    split at hit
    · cases hit
      exact step
    split at hit
    · contradiction
    next t hs =>
      split at hit
      next hc =>
        cases hit
        have comma := scan_progress hs (by rw [hc]; decide)
        exact ⟨Nat.lt_trans step.1 comma.1, comma.2⟩
      split at hit
      · cases hit
        exact step
      · contradiction

theorem arrayEntry_remaining (progress : ArrayProgress src element) (valid : pos ≤ src.length)
    (bound : src.length - pos < fuel + 1)
    (hit : arrayEntryReply src mode (element pos) = .hit part stop tr) :
    src.length - stop < fuel := by
  obtain ⟨lt, le⟩ := arrayEntry_progress progress valid hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

end Spec.TypeScript.Full
