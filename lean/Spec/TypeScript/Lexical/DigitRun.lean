import Spec.TypeScript.Lexical.Digits

namespace Spec.TypeScript

variable {src bs : Source} {pos : Nat} {radix : Radix} {run : DigitRun}

private theorem digitTail_ok {sep : Bool} (h : digitTail radix pos sep bs = .ok run) :
    ∃ used rest, bs = used ++ rest ∧ DigitSteps radix used ∧ DigitBoundary radix rest ∧
      run.stop = pos + used.length ∧ run.separated = (sep || used.contains 95) := by
  fun_induction digitTail radix pos sep bs
  case case1 =>
    cases h
    exact ⟨[], [], rfl, .nil, trivial, rfl, by simp⟩
  case case4 p s d ds hn hd ih =>
    obtain ⟨used, rest, rfl, hu, hr, hp, hs⟩ := ih h
    refine ⟨95 :: d :: used, rest, rfl, .separated hd hu, hr, ?_, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm 2] using hp
    · simpa using hs
  case case6 p s b tail hn hb ih =>
    obtain ⟨used, rest, rfl, hu, hr, hp, hs⟩ := ih h
    refine ⟨b :: used, rest, rfl, .next hb hu, hr, ?_, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hp
    · simpa [List.contains_cons, Ne.symm hn] using hs
  case case7 p s b tail hn hb =>
    cases h
    exact ⟨[], b :: tail, rfl, .nil, ⟨hn, Bool.eq_false_iff.mpr hb⟩, rfl, by simp⟩
  all_goals cases h

theorem digits_none_iff : digits src pos radix = .ok none ↔ DigitBoundary radix (src.drop pos) := by
  unfold digits
  cases src.drop pos with
  | nil => simp [DigitBoundary]
  | cons b tail =>
    by_cases hn : b = 95
    · simp [DigitBoundary, hn]
    cases hb : radix.accepts b with
    | false => simp [DigitBoundary, hn, hb]
    | true =>
      cases ht : digitTail radix (pos + 1) false tail <;>
        simp [DigitBoundary, hn, hb, ht, Except.map]

theorem digits_ok (h : digits src pos radix = .ok (some run)) :
    ∃ used rest, src.drop pos = used ++ rest ∧ DigitSequence radix used ∧ DigitBoundary radix rest ∧
      run.stop = pos + used.length ∧ run.separated = used.contains 95 := by
  unfold digits at h
  split at h
  · cases h
  next b bs he =>
    split at h
    · cases h
    next hn =>
      split at h
      next hb =>
        cases ht : digitTail radix (pos + 1) false bs with
        | error => simp [ht, Except.map] at h
        | ok r =>
          simp [ht, Except.map] at h
          subst r
          obtain ⟨used, rest, rfl, hu, hr, hp, hs⟩ := digitTail_ok ht
          refine ⟨b :: used, rest, he, .first hb hu, hr, ?_, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1] using hp
          · simpa [List.contains_cons, Ne.symm hn] using hs
      · cases h

private theorem ne_separator {b : Nat} (h : radix.accepts b = true) : b ≠ 95 := by
  rintro rfl
  simp [Radix.separator] at h

private theorem DigitSteps.read {rest : Source} (h : DigitSteps radix bs)
    (hr : DigitBoundary radix rest) (pos : Nat) (sep : Bool) :
    digitTail radix pos sep (bs ++ rest) =
      .ok ⟨pos + bs.length, sep || bs.contains 95⟩ := by
  induction h generalizing pos sep with
  | nil =>
    cases rest with
    | nil => simp [digitTail]
    | cons b tail =>
      rw [List.nil_append, digitTail.eq_def]
      simp [hr.1, hr.2]
  | @next b bs hd _ ih =>
    have hn := ne_separator hd
    rw [List.cons_append, digitTail.eq_def]
    simp [hn, hd, ih, Nat.add_assoc, Nat.add_comm 1, hn.symm]
  | @separated b bs hd _ ih =>
    have hn := ne_separator hd
    simp [digitTail, hn, hd, ih, Nat.add_assoc, Nat.add_comm 2]

theorem DigitSequence.read {rest : Source} (h : DigitSequence radix bs)
    (hr : DigitBoundary radix rest) (he : src.drop pos = bs ++ rest) :
    digits src pos radix = .ok (some ⟨pos + bs.length, bs.contains 95⟩) := by
  cases h with
  | @first b bs hd ht =>
    have hn := ne_separator hd
    simp [digits, he, hn, hd, ht.read hr, hn.symm, Except.map, Nat.add_assoc, Nat.add_comm 1]

theorem digits_progress (h : digits src pos radix = .ok (some run)) :
    pos < run.stop ∧ run.stop ≤ src.length := by
  obtain ⟨used, rest, he, hu, _, hp, _⟩ := digits_ok h
  have hl := congrArg List.length he
  cases hu
  simp only [List.length_drop, List.length_append, List.length_cons] at hl hp
  grind

private theorem DigitSteps.mem (h : DigitSteps radix bs) :
    ∀ b ∈ bs, b = 95 ∨ radix.accepts b = true := by
  induction h with
  | nil => simp
  | next hb _ ih => exact List.forall_mem_cons.mpr ⟨.inr hb, ih⟩
  | separated hb _ ih =>
    exact List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_cons.mpr ⟨.inr hb, ih⟩⟩

theorem digits_longest (h : digits src pos radix = .ok (some run)) (hs : DigitSequence radix bs)
    (hp : bs <+: src.drop pos) : pos + bs.length ≤ run.stop := by
  obtain ⟨used, rest, he, _, hr, hstop, _⟩ := digits_ok h
  rw [hstop]
  apply Nat.add_le_add_left
  apply Nat.le_of_not_gt
  intro hlt
  have hi := List.prefix_iff_getElem?.mp hp used.length hlt
  rw [he, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
  have hm : ∀ b ∈ bs, b = 95 ∨ radix.accepts b = true := by
    cases hs with
    | first hb ht => exact List.forall_mem_cons.mpr ⟨.inr hb, ht.mem⟩
  have hb := hm _ (List.getElem_mem hlt)
  cases rest with
  | nil => contradiction
  | cons b tail =>
    have eq : b = bs[used.length] := Option.some.inj hi
    rw [← eq] at hb
    exact hb.elim hr.1 (fun h => Bool.false_ne_true (hr.2.symm.trans h))

end Spec.TypeScript
