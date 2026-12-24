import Proofs.TypeScript.Check.NumberUnits
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key.rounding

open big Spec.TypeScript.Full

abbrev up (s : Int) : Nat := 10 ^ s.toNat
abbrev down (s : Int) : Nat := 10 ^ (-s).toNat

def reachable : Nat := 2000

def Near (s : Int) : Prop := -500 ≤ s ∧ s ≤ 500

theorem ten_le {k : Nat} (h : k ≤ 500) : 10 ^ k ≤ 2 ^ reachable := by
  calc 10 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by decide) k
    _ = 2 ^ (4 * k) := by rw [Nat.pow_mul]
    _ ≤ 2 ^ reachable := Nat.pow_le_pow_right (by decide) (by unfold reachable; scalar_tac)

theorem Near.up {s : Int} (h : Near s) : up s ≤ 2 ^ reachable :=
  ten_le (by have := h.2; scalar_tac)

theorem Near.down {s : Int} (h : Near s) : down s ≤ 2 ^ reachable :=
  ten_le (by have := h.1; scalar_tac)

theorem ten_pos (k : Nat) : 0 < 10 ^ k := Nat.pow_pos (by decide)

theorem scaled_lt {n m a b c : Nat} (hn : n < 2 ^ a) (hm : m ≤ 2 ^ b) (le : a + b ≤ c) :
    n * m < 2 ^ c := by
  calc n * m ≤ n * 2 ^ b := Nat.mul_le_mul_left n hm
    _ < 2 ^ a * 2 ^ b := Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos b)
    _ = 2 ^ (a + b) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) le

theorem fits_top {n k : Nat} (h : n < 2 ^ k) (le : k ≤ cap) : n < top :=
  Nat.lt_of_lt_of_le h (top_ge le)

def holder : Nat := 1075

theorem denominator_lt : NumberKey.denominator < 2 ^ holder := by
  rw [denominator_eq]
  exact Nat.pow_lt_pow_right (by decide) (by rw [places_eq]; decide)

theorem denominator_pos : 0 < NumberKey.denominator := by
  rw [denominator_eq]
  exact Nat.two_pow_pos _

theorem denominator_spec : denominator ⦃ r => Is r NumberKey.denominator ⦄ := by
  rw [denominator]
  apply WP.spec_bind one_spec
  intro b hb
  have spec := doubled_spec hb PRECISION (by
    rw [Nat.one_mul, precision]
    exact fits_top denominator_lt (by decide))
  rw [Nat.one_mul, precision] at spec
  exact spec

theorem neg_spec {s : I128} (h : Near s.val) : (-. s) ⦃ r => r.val = -s.val ⦄ := by
  have a := h.1
  have b := h.2
  step as ⟨r, hr⟩
  exact hr

theorem lift_spec {b : Big} {n k : Nat} (h : Is b n) (s : I128) (near : Near s.val)
    (hn : n < 2 ^ k) (le : k + reachable ≤ cap) : tens b s ⦃ r => Is r (n * up s.val) ⦄ :=
  tens_spec h s (fits_top (scaled_lt hn near.up (Nat.le_refl _)) le)

theorem lower_spec {b : Big} {n k : Nat} (h : Is b n) (s : I128) (near : Near s.val)
    (hn : n < 2 ^ k) (le : k + reachable ≤ cap) :
    (do let i ← -. s; tens b i) ⦃ r => Is r (n * down s.val) ⦄ := by
  apply WP.spec_bind (neg_spec near)
  intro i hi
  have spec := tens_spec h i (by
    rw [hi]
    exact fits_top (scaled_lt hn near.down (Nat.le_refl _)) le)
  rw [hi] at spec
  exact spec

theorem small_nat {v : I128} (low : 0 ≤ v.val) (high : v.val.toNat < 2 ^ 100) :
    small v ⦃ r => Is r v.val.toNat ⦄ := by
  apply small_spec v low
  rw [← Int.toNat_of_nonneg low]
  exact Int.ofNat_lt.mpr (Nat.lt_trans high (by decide))

theorem returns_spec {v s : I128} {target : Big} {u : Nat} (low : 0 ≤ v.val)
    (high : v.val.toNat < 2 ^ 100) (near : Near s.val) (hu : Is target u) :
    returns v s target ⦃ r => r = (NumberKey.roundedUnits (v.val.toNat * up s.val)
      (down s.val) == u) ⦄ := by
  rw [returns]
  apply WP.spec_bind (small_nat low high)
  intro b hb
  apply WP.spec_bind (lift_spec hb s near high (by decide))
  intro num hn
  apply WP.spec_bind one_spec
  intro b2 hb2
  apply WP.spec_bind (neg_spec near)
  intro i hi
  have one : (1 : Nat) < 2 ^ 1 := by decide
  have spec := tens_spec hb2 i (by
    rw [hi]
    exact fits_top (scaled_lt one near.down (Nat.le_refl _)) (by decide))
  rw [hi, Nat.one_mul] at spec
  apply WP.spec_bind spec
  intro den hd
  have fit : Fits (v.val.toNat * up s.val) (down s.val) := by
    refine ⟨scaled_lt high near.up (by decide), ?_, ten_pos _⟩
    exact Nat.lt_of_le_of_lt near.down (Nat.pow_lt_pow_right (by decide) (by decide))
  apply WP.spec_bind (units_spec hn hd fit)
  intro r hr
  exact same_spec hr hu

def Reach (u : Nat) (s : Int) : Prop :=
  u * down s < NumberKey.denominator * up s * 2 ^ 60

structure Units (target : Big) (u : Nat) : Prop where
  is : Is target u
  lt : u < 2 ^ NumberKey.ceiling

abbrev best (u : Nat) (s : Int) : Nat :=
  NumberKey.nearest (u * down s) (NumberKey.denominator * up s)

theorem best_le {u : Nat} {s : Int} (reach : Reach u s) : best u s ≤ 2 ^ 60 := by
  refine Nat.le_trans (nearest_le _ _) (Nat.succ_le_of_lt ?_)
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos denominator_pos (ten_pos _)), Nat.mul_comm (2 ^ 60)]
  exact reach

theorem lowered {target : Big} {u : Nat} (h : Units target u) :
    scaled target 1#i128 0#i128 ⦃ r => Is r u ⦄ :=
  copy_spec h.is (fits_top h.lt (by decide))

theorem closest_spec {target : Big} {u : Nat} (h : Units target u) {s : I128}
    (near : Near s.val) (reach : Reach u s.val) :
    closest target s ⦃ r => 0 ≤ r.val ∧ r.val.toNat = best u s.val ⦄ := by
  rw [closest]
  apply WP.spec_bind (lowered h)
  intro b hb
  apply WP.spec_bind (neg_spec near)
  intro i hi
  have wide := scaled_lt h.lt near.down (c := 4098) (by decide)
  have spec := tens_spec hb i (by rw [hi]; exact fits_top wide (by decide))
  rw [hi] at spec
  apply WP.spec_bind spec
  intro num hn
  apply WP.spec_bind denominator_spec
  intro b1 hb1
  apply WP.spec_bind (lift_spec hb1 s near denominator_lt (by decide))
  intro den hd
  have thin := scaled_lt denominator_lt near.up (c := 3075) (by decide)
  apply nearest_spec hn hd (Nat.mul_pos denominator_pos (ten_pos _))
  · exact Nat.lt_of_lt_of_le reach (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by decide)))
  · rw [Nat.mul_comm]
    exact below (k := 1) wide (by decide)
  · rw [Nat.mul_comm]
    exact below (k := 1) thin (by decide)

theorem neighbour_spec {target : Big} {u : Nat} (h : Units target u) {s v : I128}
    (near : Near s.val) (low : 0 ≤ v.val) (high : v.val.toNat ≤ 2 ^ 60) :
    neighbour v target s ⦃ r => 0 ≤ r.val ∧ r.val.toNat =
      if v.val.toNat * (NumberKey.denominator * up s.val) > u * down s.val then v.val.toNat - 1
      else v.val.toNat + 1 ⦄ := by
  rw [neighbour]
  have small := Nat.lt_of_le_of_lt high (by decide : 2 ^ 60 < 2 ^ 100)
  apply WP.spec_bind (small_nat low small)
  intro b hb
  have held : v.val.toNat * NumberKey.denominator < 2 ^ 1200 :=
    scaled_lt small (Nat.le_of_lt denominator_lt) (by decide)
  have spec := doubled_spec hb PRECISION (by
    rw [precision]
    exact fits_top held (by decide))
  rw [precision] at spec
  apply WP.spec_bind spec
  intro b1 hb1
  apply WP.spec_bind (lift_spec hb1 s near held (by decide))
  intro product hp
  apply WP.spec_bind (lowered h)
  intro b2 hb2
  apply WP.spec_bind (neg_spec near)
  intro i hi
  have spec := tens_spec hb2 i (by
    rw [hi]
    exact fits_top (scaled_lt h.lt near.down (c := 4098) (by decide)) (by decide))
  rw [hi] at spec
  apply WP.spec_bind spec
  intro over ho
  apply WP.spec_bind (less_spec ho hp)
  rintro _ rfl
  rw [← Nat.mul_assoc]
  have room : v.val ≤ 1152921504606846976 := by
    rw [← Int.toNat_of_nonneg low]
    exact Int.ofNat_le.mpr high
  by_cases gt : u * down s.val < v.val.toNat * NumberKey.denominator * up s.val
  · rw [decide_eq_true gt, ite_eq_left gt]
    simp only [↓reduceIte]
    have pos : 0 < v.val.toNat := by
      by_cases zero : v.val.toNat = 0
      · rw [zero, Nat.zero_mul, Nat.zero_mul] at gt
        exact absurd gt (Nat.not_lt_zero _)
      · exact Nat.pos_of_ne_zero zero
    clear gt hp ho held small high hb hb1 hb2 spec
    step as ⟨r, hr⟩
    constructor <;> scalar_tac
  · rw [decide_eq_false gt, ite_eq_right gt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    clear gt hp ho held small high hb hb1 hb2 spec
    step as ⟨r, hr⟩
    constructor <;> scalar_tac

structure Shown (v s : I128) (n : Nat) (i : Int) : Prop where
  low : 0 ≤ v.val
  high : v.val.toNat ≤ 2 ^ 61
  near : Near s.val
  value : v.val.toNat = n
  scale : s.val = i

theorem candidate_spec {target : Big} {u : Nat} (h : Units target u) {s : I128}
    (near : Near s.val) (reach : Reach u s.val) :
    candidate target s ⦃ r => match r with
      | none => NumberKey.candidate u s.val = none
      | some v => ∃ n, NumberKey.candidate u s.val = some n ∧ Shown v s n s.val ⦄ := by
  rw [candidate]
  apply WP.spec_bind (closest_spec h near reach)
  rintro v ⟨low, hv⟩
  have high : v.val.toNat ≤ 2 ^ 60 := by
    rw [hv]
    exact best_le reach
  have wide := Nat.lt_of_le_of_lt high (by decide : 2 ^ 60 < 2 ^ 100)
  apply WP.spec_bind (returns_spec low wide near h.is)
  rintro _ rfl
  have shape : NumberKey.candidate u s.val =
      if NumberKey.roundedUnits (best u s.val * up s.val) (down s.val) == u then
        some (best u s.val)
      else
        let other := if best u s.val * (NumberKey.denominator * up s.val) > u * down s.val
          then best u s.val - 1 else best u s.val + 1
        if NumberKey.roundedUnits (other * up s.val) (down s.val) == u then some other
        else none := by
    unfold NumberKey.candidate NumberKey.ratio
    dsimp only
    split
    · rfl
    · split <;>
      · simp only [guard]
        split <;> rfl
  rw [shape, ← hv]
  cases first : NumberKey.roundedUnits (v.val.toNat * up s.val) (down s.val) == u with
  | true =>
    simp only [↓reduceIte]
    exact (WP.spec_ok _).mpr ⟨_, rfl, low, Nat.le_trans high (by decide), near, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (neighbour_spec h near low high)
    rintro w ⟨wlow, hw⟩
    rw [← hw]
    have whigh : w.val.toNat ≤ 2 ^ 61 := by
      rw [hw]
      split
      · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans high (by decide))
      · exact Nat.le_trans (Nat.succ_le_succ high) (by decide)
    apply WP.spec_bind (returns_spec wlow
      (Nat.lt_of_le_of_lt whigh (by decide)) near h.is)
    rintro _ rfl
    cases second : NumberKey.roundedUnits (w.val.toNat * up s.val) (down s.val) == u with
    | true =>
      simp only [↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨_, rfl, wlow, whigh, near, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr trivial

end seedbed_typescript.check.number_key.rounding
