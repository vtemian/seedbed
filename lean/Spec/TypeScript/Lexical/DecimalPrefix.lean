import Spec.TypeScript.Lexical.DecimalBody
import Spec.TypeScript.Lexical.DigitPrefix

namespace Spec.TypeScript

variable {src : Source} {pos cut : Nat} {part : DigitRun} {body : DecimalBody}

private theorem legacy_none_take (h : legacyInteger src pos = none) (cut : Nat) :
    legacyInteger (src.take cut) pos = none := by
  unfold legacyInteger at h ⊢
  rw [List.drop_take]
  split
  next b bs he =>
    obtain ⟨rest, hr⟩ := List.take_prefix (cut - pos) (src.drop pos)
    rw [he] at hr
    rw [← hr] at h
    simp at h
    simp [h]
  · rfl

private theorem byte_take (src : Source) (h : pos < cut) :
    readByte (src.take cut) pos = readByte src pos := by
  rw [readByte, readByte, List.getElem?_take_of_lt h]

private theorem integer_take {r : Option DigitRun} (h : decimalInteger src pos = .ok r)
    (hc : pos + 1 < cut) (hr : ∀ d ∈ r, d.stop < cut) :
    decimalInteger (src.take cut) pos = .ok r := by
  unfold decimalInteger at h ⊢
  rw [byte_take src (Nat.lt_of_succ_lt hc)]
  split at h
  · exact h
  next first he =>
    have hn : first.next = pos + 1 := by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp he
      rfl
    simp only [hn, match_single_take src hc] at h ⊢
    split at h
    next hz => simpa [hz] using h
    next hz =>
      split at h
      next hd =>
        simp only [hz, hd, ite_false, ite_true]
        cases r with
        | none => exact digits_none_take h cut
        | some d => exact digits_take h (hr d rfl)
      next hd => simpa [hz, hd] using h

private theorem required_take (h : requiredDigits src pos .decimal = .ok part)
    (hc : part.stop < cut) : requiredDigits (src.take cut) pos .decimal = .ok part :=
  requiredDigits_iff.mpr (digits_take (requiredDigits_iff.mp h) hc)

private theorem withExponent_take {dot : Bool} (h : withExponent src part dot = .ok body)
    (hb : part.stop ≤ src.length) (hc : body.stop < cut) :
    withExponent (src.take cut) part dot = .ok body := by
  have hp := Nat.lt_of_le_of_lt (withExponent_bounds hb h).1 hc
  unfold withExponent exponent at h ⊢
  rw [byte_take src hp]
  cases he : readByte src part.stop with
  | none => simpa [he] using h
  | some first =>
    by_cases hm : first.value = 69 ∨ first.value = 101
    · simp only [he, hm, ite_true] at h ⊢
      cases hr : requiredDigits src (exponentSign src first.next).2 .decimal <;>
        simp only [hr] at h
      · contradiction
      next run =>
        cases h
        have hs := Nat.lt_of_le_of_lt (exponentSign_le _ _)
          (Nat.lt_trans (requiredDigits_progress hr).1 hc)
        have eq : exponentSign (src.take cut) first.next = exponentSign src first.next := by
          unfold exponentSign
          rw [byte_take src hs]
        rw [eq, required_take hr hc]
    · simpa [he, hm] using h

private theorem tail_take (h : decimalTail src part = .ok body)
    (hb : part.stop ≤ src.length) (hc : body.stop < cut) :
    decimalTail (src.take cut) part = .ok body := by
  have hp := Nat.lt_of_le_of_lt (decimalTail_bounds hb h).1 hc
  unfold decimalTail fraction at h ⊢
  rw [match_single_take src hp]
  cases he : matchBytes src part.stop [46] with
  | none =>
    simp only [he] at h
    exact withExponent_take h hb hc
  | some start =>
    simp only [he] at h ⊢
    cases hd : digits src start .decimal <;> simp only [hd] at h
    · contradiction
    next r =>
      cases r <;> dsimp only at h
      · rw [digits_none_take hd cut]
        exact withExponent_take h ((matchBytes_bounds he).2 (by decide)) hc
      next d =>
        have hd' := (digits_progress hd).2
        have hl := Nat.lt_of_le_of_lt (withExponent_bounds
          (part := ⟨d.stop, part.separated || d.separated⟩) hd' h).1 hc
        rw [digits_take hd hl]
        exact withExponent_take h hd' hc

private theorem dot_take (h : dotFraction src pos = .ok (some body)) (hc : body.stop < cut) :
    dotFraction (src.take cut) pos = .ok (some body) := by
  have hp := Nat.lt_trans (dotFraction_progress h).1 hc
  unfold dotFraction at h ⊢
  rw [match_single_take src hp]
  split at h
  · cases h
  next start he =>
    split at h
    next hd =>
      split at h
      · contradiction
      next d hr =>
        obtain ⟨hl, hh⟩ := requiredDigits_progress hr
        have ht := Nat.lt_of_le_of_lt (withExponent_bounds hh (decimalBody_map_some h)).1 hc
        simp [List.getElem?_take_of_lt (Nat.lt_trans hl ht), hd, required_take hr ht,
          withExponent_take (decimalBody_map_some h) hh hc, Except.map]
    · cases h

theorem decimalBody_take (h : decimalBody src pos = .ok (some body)) (hc : body.stop < cut) :
    decimalBody (src.take cut) pos = .ok (some body) := by
  have hp := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (decimalBody_progress h).1) hc
  unfold decimalBody at h ⊢
  split at h
  · contradiction
  next he =>
    rw [legacy_none_take he cut]
    split at h
    · contradiction
    next hi =>
      simp [integer_take hi hp (by simp), dot_take h hc]
    next d hi =>
      have hb := (decimalInteger_progress hi).2
      have hl := Nat.lt_of_le_of_lt (decimalTail_bounds hb (decimalBody_map_some h)).1 hc
      simp [integer_take hi hp (by simpa), tail_take (decimalBody_map_some h) hb hc, Except.map]

end Spec.TypeScript
