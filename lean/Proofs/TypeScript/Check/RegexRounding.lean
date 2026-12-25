import Proofs.TypeScript.Check.NumberRounding
import Spec.TypeScript.Regex.Quantifier
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.quantifier

open Spec.TypeScript
open Spec.TypeScript.Full
open seedbed_typescript.check.number_key.big
open seedbed_typescript.check.number_key.rounding

theorem nearest_mono {a b s : Nat} (h : a ≤ b) : NumberKey.nearest a s ≤ NumberKey.nearest b s := by
  have q := Nat.div_le_div_right (c := s) h
  unfold NumberKey.nearest
  dsimp only
  rcases Nat.lt_or_eq_of_le q with less_ | same
  · split_ifs <;> scalar_tac
  · have r : a % s ≤ b % s := by
      have ha := Nat.div_add_mod a s
      have hb := Nat.div_add_mod b s
      rw [same] at ha
      scalar_tac
    rw [same]
    split_ifs with one two
    · exact Nat.le_refl _
    · exfalso
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at one two
      scalar_tac
    · exact Nat.le_succ _
    · exact Nat.le_refl _

theorem nearest_scaled {a s k : Nat} (pos : 0 < k) :
    NumberKey.nearest (a * k) (s * k) = NumberKey.nearest a s := by
  unfold NumberKey.nearest
  dsimp only
  rw [Nat.mul_div_mul_right a s pos, Nat.mul_mod_mul_right]
  have one : (a % s * k * 2 > s * k) = (a % s * 2 > s) := by
    rw [show a % s * k * 2 = a % s * 2 * k by ring]
    exact propext (Nat.mul_lt_mul_right pos)
  have two : (a % s * k * 2 == s * k) = (a % s * 2 == s) := by
    rw [show a % s * k * 2 = a % s * 2 * k by ring, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact Nat.mul_right_cancel_iff pos
  simp only [one, two]

theorem nearest_exact (q s : Nat) (pos : 0 < s) : NumberKey.nearest (q * s) s = q := by
  unfold NumberKey.nearest
  dsimp only
  rw [Nat.mul_div_cancel q pos, Nat.mul_mod_left]
  have off : (0 == s) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt pos)
  simp [off]

def spacing (n : Nat) : Nat := 2 ^ (n.log2 - 52)

theorem spacing_pos (n : Nat) : 0 < spacing n := Nat.two_pow_pos _

theorem log_shift {n : Nat} (h : n ≠ 0) (k : Nat) : (n * 2 ^ k).log2 = n.log2 + k := by
  rw [Nat.log2_eq_iff (Nat.mul_ne_zero h (Nat.ne_of_gt (Nat.two_pow_pos k)))]
  constructor
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le h)
  · rw [show n.log2 + k + 1 = n.log2 + 1 + k by ring, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos k)

theorem power_split {a b c : Nat} (h : a = b + c) : 2 ^ a = 2 ^ b * 2 ^ c := by
  rw [h, Nat.pow_add]

theorem rounded_generates (n : Nat) :
    Regex.roundedCount n = NumberKey.nearest n (spacing n) * spacing n := by
  unfold Regex.roundedCount NumberKey.nearest
  dsimp only
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
  change (if (decide ((n - n / spacing n * spacing n) * 2 > spacing n) ||
    (n - n / spacing n * spacing n) * 2 == spacing n && n / spacing n % 2 == 1) = true then
      n / spacing n * spacing n + spacing n else n / spacing n * spacing n) = _
  have rest : n - n / spacing n * spacing n = n % spacing n := by
    have := Nat.div_add_mod n (spacing n)
    rw [Nat.mul_comm] at this
    scalar_tac
  rw [rest]
  split_ifs
  · rw [Nat.succ_mul]
  · rfl

theorem rounded_shift (n k : Nat) (deep : 52 ≤ k) :
    NumberKey.nearest (n * 2 ^ k) (2 ^ (n.log2 + k - 52)) * 2 ^ (n.log2 + k - 52) =
      Regex.roundedCount n * 2 ^ k := by
  rw [rounded_generates]
  by_cases wide : 52 ≤ n.log2
  · have split_ : 2 ^ (n.log2 + k - 52) = spacing n * 2 ^ k :=
      power_split (by scalar_tac)
    rw [split_, nearest_scaled (Nat.two_pow_pos k), Nat.mul_assoc]
  · have one : spacing n = 1 := by
      rw [spacing, show n.log2 - 52 = 0 by scalar_tac]
      rfl
    have split_ : 2 ^ k = 2 ^ (52 - n.log2) * 2 ^ (n.log2 + k - 52) :=
      power_split (by scalar_tac)
    have plain := nearest_exact n 1 (by decide)
    rw [Nat.mul_one] at plain
    rw [one, plain, Nat.mul_one, split_, ← Nat.mul_assoc, nearest_exact _ _ (Nat.two_pow_pos _)]

theorem rounded_units (n : Nat) :
    NumberKey.roundedUnits n 1 = Regex.roundedCount n * NumberKey.denominator := by
  rcases Nat.eq_zero_or_pos n with rfl | some_
  · have : Regex.roundedCount 0 = 0 := by decide
    rw [this]
    simp [NumberKey.roundedUnits, NumberKey.nearest]
  unfold NumberKey.roundedUnits
  dsimp only
  rw [Nat.div_one, Nat.one_mul, denominator_eq, log_shift (Nat.ne_of_gt some_)]
  exact rounded_shift n _ (by rw [places_eq]; decide)

theorem rounded_mono {a b : Nat} (h : a ≤ b) : Regex.roundedCount a ≤ Regex.roundedCount b := by
  rcases Nat.eq_zero_or_pos a with rfl | some_
  · have : Regex.roundedCount 0 = 0 := by decide
    rw [this]
    exact Nat.zero_le _
  have someb : b ≠ 0 := by scalar_tac
  have low : 2 ^ b.log2 ≤ b := Nat.log2_self_le someb
  have over : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  rw [rounded_generates, rounded_generates]
  by_cases same : a.log2 = b.log2
  · rw [show spacing a = spacing b by rw [spacing, spacing, same]]
    exact Nat.mul_le_mul_right _ (nearest_mono h)
  have less_ : a.log2 + 1 ≤ b.log2 := by
    have : a.log2 ≤ b.log2 := (Nat.le_log2 someb).mpr (Nat.le_trans (Nat.log2_self_le
      (Nat.ne_of_gt some_)) h)
    scalar_tac
  have top_ (n : Nat) (big : 52 ≤ n.log2) : 2 ^ n.log2 = 2 ^ 52 * spacing n := by
    rw [spacing, ← Nat.pow_add]
    congr 1
    scalar_tac
  have small_ (n : Nat) (few : n.log2 < 52) : spacing n = 1 := by
    rw [spacing, show n.log2 - 52 = 0 by scalar_tac]
    rfl
  have plain (n : Nat) (few : n.log2 < 52) : NumberKey.nearest n (spacing n) * spacing n = n := by
    have e := nearest_exact n 1 (by decide)
    rw [Nat.mul_one] at e
    rw [small_ n few, e, Nat.mul_one]
  have left : NumberKey.nearest a (spacing a) * spacing a ≤ 2 ^ (a.log2 + 1) := by
    by_cases few : a.log2 < 52
    · rw [plain a few]
      exact Nat.le_of_lt over
    · rw [Nat.pow_succ, top_ a (Nat.le_of_not_lt few),
        show 2 ^ 52 * spacing a * 2 = 2 ^ 53 * spacing a by ring]
      apply Nat.mul_le_mul_right
      have up := nearest_mono (s := spacing a) (show a ≤ 2 ^ 53 * spacing a by
        rw [Nat.pow_succ, top_ a (Nat.le_of_not_lt few)] at over
        scalar_tac)
      rwa [nearest_exact _ _ (spacing_pos _)] at up
  have right : 2 ^ b.log2 ≤ NumberKey.nearest b (spacing b) * spacing b := by
    by_cases few : b.log2 < 52
    · rw [plain b few]
      exact low
    · rw [top_ b (Nat.le_of_not_lt few)] at low ⊢
      apply Nat.mul_le_mul_right
      have up := nearest_mono (s := spacing b) low
      rwa [nearest_exact _ _ (spacing_pos _)] at up
  exact Nat.le_trans left (Nat.le_trans (Nat.pow_le_pow_right (by decide) less_) right)

theorem rounded_lt (a b : Nat) :
    (NumberKey.roundedUnits a 1 < NumberKey.roundedUnits b 1) =
      (Regex.roundedCount a < Regex.roundedCount b) := by
  rw [rounded_units, rounded_units]
  exact propext (Nat.mul_lt_mul_right denominator_pos)

end seedbed_typescript.check.regex.quantifier
