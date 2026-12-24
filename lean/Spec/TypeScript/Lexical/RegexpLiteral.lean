import Spec.TypeScript.Lexical.RegexpBody
import Spec.TypeScript.Lexical.RegexpFlags

namespace Spec.TypeScript

structure RegexpLiteral where
  span : Span
  close : Nat
  deriving DecidableEq, Repr

def regexpOpen (src : Source) (pos : Nat) : Option Nat := do
  let start ← matchBytes src pos [47]
  if (matchBytes src start [47]).isSome || (matchBytes src start [42]).isSome then none
  else some start

def regexpLiteral (src : Source) (pos : Nat) : Except Diagnostic (Option RegexpLiteral) :=
  match regexpOpen src pos with
  | none => .ok none
  | some start =>
    match regexpBody src pos start with
    | .error d => .error d
    | .ok close =>
      match regexpFlags src (close + 1) with
      | .error d => .error d
      | .ok stop => .ok (some ⟨⟨pos, stop⟩, close⟩)

variable {src : Source} {pos start : Nat} {r : RegexpLiteral}

theorem regexpOpen_some :
    regexpOpen src pos = some start ↔ matchBytes src pos [47] = some start ∧
      matchBytes src start [47] = none ∧ matchBytes src start [42] = none := by
  cases h : matchBytes src pos [47] with
  | none => simp [regexpOpen, h]
  | some body =>
    cases hs : matchBytes src body [47] <;> cases ht : matchBytes src body [42] <;>
      simp [regexpOpen, h, hs, ht] <;> grind

theorem regexpLiteral_none :
    regexpLiteral src pos = .ok none ↔ regexpOpen src pos = none := by
  unfold regexpLiteral
  grind

theorem regexpLiteral_some :
    regexpLiteral src pos = .ok (some r) ↔
      r.span.start = pos ∧ regexpOpen src pos = some (pos + 1) ∧
      regexpBody src pos (pos + 1) = .ok r.close ∧
      regexpFlags src (r.close + 1) = .ok r.span.stop := by
  constructor
  · intro h
    unfold regexpLiteral at h
    split at h
    · cases h
    next start ho =>
      have hw : start = pos + 1 := (matchBytes_bounds (regexpOpen_some.mp ho).1).1
      subst start
      split at h
      · contradiction
      next close hb =>
        split at h
        · contradiction
        next stop hf => cases h; exact ⟨rfl, ho, hb, hf⟩
  · obtain ⟨⟨first, stop⟩, close⟩ := r
    rintro ⟨hs, ho, hb, hf⟩
    dsimp only at hs hb hf
    simp [regexpLiteral, hs, ho, hb, hf]

end Spec.TypeScript
