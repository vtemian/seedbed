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

private theorem after_steps {radix : Radix} {before rest : Source} {e : Diagnostic}
    (hs : DigitSteps radix before) (pos : Nat) (sep : Bool)
    (he : malformed radix (pos + before.length) rest e) :
    digitTail radix pos sep (before ++ 95 :: rest) = .error e := by
  induction hs generalizing pos sep with
  | nil =>
    cases rest with
    | nil => simp [malformed] at he; simp [digitTail, he]
    | cons b tail =>
      by_cases hb : b = 95
      · simp [malformed, hb] at he
        simp [digitTail, hb, he]
      · simp [malformed, hb, DigitBoundary] at he
        simp [digitTail, hb, he.1, he.2]
  | @next b bs hd _ ih =>
    have hn := Radix.ne_separator hd
    rw [List.cons_append, digitTail.eq_def]
    simp only [hn, hd, ite_false, ite_true]
    apply ih
    simpa [Nat.add_assoc, Nat.add_comm 1] using he
  | @separated b bs hd _ ih =>
    have hn := Radix.ne_separator hd
    simp only [List.cons_append, digitTail, hn, hd, ite_false, ite_true]
    apply ih
    simpa [Nat.add_assoc, Nat.add_comm 2] using he

theorem digits_error {src : Source} {pos : Nat} {radix : Radix} {e : Diagnostic} :
    digits src pos radix = .error e ↔
    ∃ before rest, src.drop pos = before ++ 95 :: rest ∧
      (before = [] ∧ e = ⟨.numericSeparator, pos⟩ ∨
       DigitSequence radix before ∧
        if rest.head? = some 95 then e = ⟨.consecutiveNumericSeparators, pos + before.length + 1⟩
        else DigitBoundary radix rest ∧ e = ⟨.numericSeparator, pos + before.length⟩) := by
  constructor
  case mpr =>
    rintro ⟨before, rest, hs, ⟨rfl, rfl⟩ | ⟨hb, he⟩⟩
    · simp [digits, hs]
    cases hb with
    | @first b bs hd ht =>
      have hn := Radix.ne_separator hd
      have hh : malformed radix (pos + 1 + bs.length) rest e := by
        rw [Nat.add_right_comm]
        exact he
      simp [digits, hs, hn, hd, after_steps ht _ false hh, Except.map]
  intro h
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
