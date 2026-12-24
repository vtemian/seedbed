import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ArrayEval
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

abbrev ArrayPart := Node × Option Bool

def arrayEntryReply (src : Read.Input) (mode : Mode) (item : Reply Node) : Reply ArrayPart :=
  match item with
  | .fail why => .fail why
  | .hit value next first =>
    if value.kind = .omittedExpression then .hit (value, none) next first
    else
      match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes next .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .comma then
          .hit (value, some true) t.span.stop (first.append {tokens := [t]})
        else if t.kind = .rightBracket then .hit (value, some false) next first
        else .fail (.syntaxError next)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop fuel : Nat}
  {tr : Derivation} {mode : Mode} {element : Nat → Reply Node} {part : ArrayPart}

theorem eval_arrayEntry {r : Rule} (item : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (arrayEntry item) =
      arrayEntryReply src ctx.mode (Doc.eval src.entry src.bytes call ctx pos item) := by
  rw [arrayEntry, Doc.eval]
  unfold arrayEntryReply
  cases Doc.eval src.entry src.bytes call ctx pos item with
  | fail => rfl
  | hit v q first =>
    by_cases ho : v.kind = .omittedExpression
    · simp [ho]
    simp only [arraySeparator, tok, Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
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
    ArrayProgress src (Read.run (incremental extra) src d .binding_element ctx) := by
  intro p v q first valid hit
  exact Read.incremental_progress (r := .binding_element) rfl valid hit

theorem arrayEntry_progress (progress : ArrayProgress src element) (valid : pos ≤ src.bytes.length)
    (hit : arrayEntryReply src mode (element pos) = .hit part stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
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
        have comma := Read.scan_progress (src := src) hs (by rw [hc]; decide)
        exact ⟨Nat.lt_trans step.1 comma.1, comma.2⟩
      split at hit
      · cases hit
        exact step
      · contradiction

theorem arrayEntry_remaining (progress : ArrayProgress src element) (valid : pos ≤ src.bytes.length)
    (bound : src.bytes.length - pos < fuel + 1)
    (hit : arrayEntryReply src mode (element pos) = .hit part stop tr) :
    src.bytes.length - stop < fuel := by
  obtain ⟨lt, le⟩ := arrayEntry_progress progress valid hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

end Spec.TypeScript.Full
