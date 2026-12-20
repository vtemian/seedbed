import Spec.TypeScript.Lexical.Digits

namespace Spec.TypeScript

private def malformed (radix : Radix) (pos : Nat) (rest : Source) (e : Diagnostic) : Prop :=
  if rest.head? = some 95 then e = ⟨.consecutiveNumericSeparators, pos + 1⟩
  else DigitBoundary radix rest ∧ e = ⟨.numericSeparator, pos⟩

private theorem digitTail_error {src : Source} {pos : Nat} {radix : Radix} {separated : Bool}
    {e : Diagnostic} (h : digitTail radix pos separated src = .error e) :
    ∃ before rest, src = before ++ 95 :: rest ∧ DigitSteps radix before ∧
      malformed radix (pos + before.length) rest e := by
  fun_induction digitTail radix pos separated src
  case case2 =>
    cases h
    exact ⟨[], [], rfl, .nil, by simp [malformed, DigitBoundary]⟩
  case case3 _ _ ds =>
    cases h
    exact ⟨[], 95 :: ds, rfl, .nil, by simp [malformed]⟩
  case case4 _ _ d _ hn hd ih =>
    obtain ⟨before, rest, rfl, hs, he⟩ := ih h
    rw [Nat.add_right_comm] at he
    exact ⟨95 :: d :: before, rest, rfl, .separated hd hs, he⟩
  case case5 _ _ d ds hn hd =>
    cases h
    exact ⟨[], d :: ds, rfl, .nil, by simp [malformed, DigitBoundary, hn, hd]⟩
  case case6 _ _ b _ hn hb ih =>
    obtain ⟨before, rest, rfl, hs, he⟩ := ih h
    rw [Nat.add_right_comm] at he
    exact ⟨b :: before, rest, rfl, .next hb hs, he⟩
  all_goals contradiction

theorem digits_error {src : Source} {pos : Nat} {radix : Radix} {e : Diagnostic}
    (h : digits src pos radix = .error e) :
    ∃ before rest, src.drop pos = before ++ 95 :: rest ∧
      (before = [] ∧ e = ⟨.numericSeparator, pos⟩ ∨
       DigitSequence radix before ∧
        if rest.head? = some 95 then e = ⟨.consecutiveNumericSeparators, pos + before.length + 1⟩
        else DigitBoundary radix rest ∧ e = ⟨.numericSeparator, pos + before.length⟩) := by
  unfold digits at h
  split at h
  · contradiction
  next b bs hs =>
    split at h
    next hb =>
      cases h
      exact ⟨[], bs, by rw [hs, hb]; rfl, .inl ⟨rfl, rfl⟩⟩
    split at h
    next hd =>
      cases ht : digitTail radix (pos + 1) false bs with
      | ok => simp [ht, Except.map] at h
      | error err =>
        simp [ht, Except.map] at h
        subst err
        obtain ⟨before, rest, hr, hp, he⟩ := digitTail_error ht
        rw [Nat.add_right_comm] at he
        exact ⟨b :: before, rest, by rw [hs, hr]; rfl, .inr ⟨.first hd hp, he⟩⟩
    · contradiction

end Spec.TypeScript
