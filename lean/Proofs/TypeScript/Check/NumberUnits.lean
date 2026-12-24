import Proofs.TypeScript.Check.NumberBig
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key.rounding

open big Spec.TypeScript.Full

theorem radix_eq : radix = 2 ^ 60 := by
  unfold radix
  decide

def cap : Nat := 60 * room

theorem top_eq : top = 2 ^ cap := by
  rw [cap, Nat.pow_mul, ← radix_eq, top]

theorem top_ge {k : Nat} (h : k ≤ cap) : 2 ^ k ≤ top := by
  rw [top_eq]
  exact Nat.pow_le_pow_right (by decide) h

theorem below {n a k : Nat} (h : n < 2 ^ a) (le : a + k ≤ cap) : n * 2 ^ k < top := by
  refine Nat.lt_of_lt_of_le ?_ (top_ge le)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k)

theorem below_twice {n a k : Nat} (h : n < 2 ^ a) (le : a + (k + 1) ≤ cap) :
    n * 2 ^ k * 2 < top := by
  rw [Nat.mul_assoc, ← Nat.pow_succ]
  exact below h le

theorem copy_spec {b : Big} {n : Nat} (h : Is b n) (fits : n < top) :
    scaled b 1#i128 0#i128 ⦃ r => Is r n ⦄ := by
  have spec := scaled_spec h 1#i128 0#i128 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by change n * 1 + 0 < top; rw [Nat.mul_one]; exact fits)
  apply WP.spec_mono spec
  intro r hr
  change Is r (n * 1 + 0) at hr
  rw [Nat.mul_one] at hr
  exact hr

theorem twice_spec {b : Big} {n : Nat} (h : Is b n) (fits : n * 2 < top) :
    scaled b 2#i128 0#i128 ⦃ r => Is r (n * 2) ⦄ :=
  scaled_spec h 2#i128 0#i128 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ fits

theorem one_spec : small 1#i128 ⦃ r => Is r 1 ⦄ :=
  small_spec 1#i128 (by decide) (by decide)

structure Step (t d e : Nat) : Prop where
  over : t < d * 2 ^ 53 * 2 ^ e
  least : e = 0 ∨ d * 2 ^ 53 * 2 ^ (e - 1) ≤ t

theorem Step.exact {t d e : Nat} (h : Step t d e) (pos : 0 < d) : (t / d).log2 - 52 = e := by
  have over : t / d < 2 ^ (52 + e + 1) := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm, show 52 + e + 1 = 53 + e by ring, Nat.pow_add,
      ← Nat.mul_assoc]
    exact h.over
  rcases h.least with zero | least
  · by_cases none : t / d = 0
    · rw [none, zero]
      decide
    · have := (Nat.log2_lt none).mpr over
      scalar_tac
  · by_cases zero : e = 0
    · by_cases none : t / d = 0
      · rw [none, zero]
        decide
      · have := (Nat.log2_lt none).mpr over
        scalar_tac
    · have low : 2 ^ (52 + e) ≤ t / d := by
        rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm, show 52 + e = 53 + (e - 1) by scalar_tac,
          Nat.pow_add, ← Nat.mul_assoc]
        exact least
      have none : t / d ≠ 0 :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) low)
      have a := (Nat.log2_lt none).mpr over
      have b := (Nat.le_log2 none).mpr low
      scalar_tac

theorem step_loop_spec {t d : Nat} {num : Big} (ht : Is num t) (fits : t * 2 < top)
    (fuel : Nat) (e : I128) (low : 0 ≤ e.val) (room : e.val.toNat + fuel ≤ cap)
    (divisor limit : Big) (hd : Is divisor (d * 2 ^ e.val.toNat))
    (hl : Is limit (d * 2 ^ 53 * 2 ^ e.val.toNat))
    (reach : t < d * 2 ^ 53 * 2 ^ (e.val.toNat + fuel))
    (least : e.val.toNat = 0 ∨ d * 2 ^ 53 * 2 ^ (e.val.toNat - 1) ≤ t) :
    step_loop num e divisor limit ⦃ r => 0 ≤ r.1.val ∧ r.1.val.toNat ≤ cap ∧
      Is r.2 (d * 2 ^ r.1.val.toNat) ∧ Step t d r.1.val.toNat ⦄ := by
  induction fuel generalizing e divisor limit with
  | zero =>
    rw [step_loop.eq_def]
    apply WP.spec_bind (less_spec ht hl)
    rintro _ rfl
    rw [decide_eq_true (by exact reach)]
    simp only [↓reduceIte]
    exact (WP.spec_ok _).mpr ⟨low, Nat.le_trans (Nat.le_add_right _ _) room, hd, reach, least⟩
  | succ fuel ih =>
    rw [step_loop.eq_def]
    apply WP.spec_bind (less_spec ht hl)
    rintro _ rfl
    by_cases over : t < d * 2 ^ 53 * 2 ^ e.val.toNat
    · rw [decide_eq_true over]
      simp only [↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨low, Nat.le_trans (Nat.le_add_right _ _) room, hd, over, least⟩
    · rw [decide_eq_false over]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have under := Nat.not_lt.mp over
      have wide : d * 2 ^ 53 * 2 ^ e.val.toNat * 2 < top :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 under) fits
      have thin : d * 2 ^ e.val.toNat * 2 < top := by
        refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ ?_)) wide
        exact Nat.le_mul_of_pos_right d (Nat.two_pow_pos 53)
      apply WP.spec_bind (twice_spec hd thin)
      intro divisor1 hd1
      apply WP.spec_bind (twice_spec hl wide)
      intro limit1 hl1
      have small : e.val < 12000 := by
        clear reach least under wide thin over hd hl hd1 hl1 ih fits
        have : cap = 12000 := by decide
        scalar_tac
      step as ⟨e1, he⟩
      have next : e1.val.toNat = e.val.toNat + 1 := by
        clear reach least under wide thin over hd hl hd1 hl1 ih fits
        scalar_tac
      apply ih e1 (by rw [he]; exact Int.add_nonneg low (by decide)) (by
        rw [next, Nat.add_assoc, Nat.add_comm 1]
        exact room) divisor1 limit1
      · rw [next, Nat.pow_succ (m := e.val.toNat), ← Nat.mul_assoc]
        exact hd1
      · rw [next, Nat.pow_succ (m := e.val.toNat), ← Nat.mul_assoc]
        exact hl1
      · rw [next, Nat.add_assoc, Nat.add_comm 1]
        exact reach
      · rw [next]
        exact Or.inr under

theorem step_spec {t d : Nat} {num den : Big} (ht : Is num t) (hd : Is den d) (pos : 0 < d)
    (fits : t * 2 < top) (wide : d * 2 ^ 53 < top) :
    step num den ⦃ r => 0 ≤ r.1.val ∧ r.1.val.toNat ≤ cap ∧
      Is r.2 (d * 2 ^ r.1.val.toNat) ∧ Step t d r.1.val.toNat ⦄ := by
  rw [step]
  apply WP.spec_bind (copy_spec hd
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right d (Nat.two_pow_pos 53)) wide))
  intro b hb
  apply WP.spec_bind (doubled_spec hb 53#i128 wide)
  intro limit hl
  apply step_loop_spec ht fits cap 0#i128 (Int.le_refl 0) (Nat.le_refl _) den limit
  · change Is den (d * 1)
    rw [Nat.mul_one]
    exact hd
  · change Is limit (d * 2 ^ 53 * 1)
    rw [Nat.mul_one]
    exact hl
  · have zero : (0#i128).val.toNat = 0 := rfl
    rw [zero, Nat.zero_add, ← top_eq]
    refine Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right t (by decide)) fits) ?_
    exact Nat.le_mul_of_pos_left top (Nat.mul_pos pos (Nat.two_pow_pos 53))
  · exact Or.inl rfl

theorem nearest_le (m n : Nat) : NumberKey.nearest m n ≤ m / n + 1 := by
  rw [NumberKey.nearest]
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem denominator_eq : NumberKey.denominator = 2 ^ NumberKey.places := by
  rw [NumberKey.denominator]

theorem places_eq : NumberKey.places = 1074 := by
  rw [NumberKey.places]

theorem precision : 2 ^ PRECISION.val.toNat = NumberKey.denominator := by
  have e : PRECISION.val.toNat = NumberKey.places := by
    rw [places_eq]
    unfold PRECISION
    rfl
  rw [e, denominator_eq]

def broad : Nat := 10000

structure Fits (n d : Nat) : Prop where
  num : n < 2 ^ broad
  den : d < 2 ^ broad
  pos : 0 < d

theorem units_spec {n d : Nat} {num den : Big} (hn : Is num n) (hd : Is den d) (fit : Fits n d) :
    units num den ⦃ r => Is r (NumberKey.roundedUnits n d) ⦄ := by
  rw [units]
  have pos := fit.pos
  have b0 : n * 2 ^ PRECISION.val.toNat < top := by
    rw [precision, denominator_eq]
    exact below fit.num (by rw [places_eq]; decide)
  apply WP.spec_bind (doubled_spec hn PRECISION b0)
  intro over ht
  rw [precision] at ht b0
  have b1 : n * NumberKey.denominator * 2 < top := by
    rw [denominator_eq]
    exact below_twice fit.num (by rw [places_eq]; decide)
  apply WP.spec_bind (step_spec ht hd pos b1 (below fit.den (by decide)))
  rintro ⟨e, divisor⟩ ⟨e0, _, hv, at_⟩
  dsimp only at e0 hv at_ ⊢
  have same := at_.exact pos
  have positive : 0 < d * 2 ^ e.val.toNat := Nat.mul_pos pos (Nat.two_pow_pos _)
  have small : n * NumberKey.denominator < d * 2 ^ e.val.toNat * 2 ^ 53 := by
    rw [Nat.mul_right_comm]
    exact at_.over
  have wide : 2 * (d * 2 ^ e.val.toNat) < top := by
    rcases at_.least with zero | least
    · rw [zero, Nat.pow_zero, Nat.mul_one, Nat.mul_comm]
      exact below (k := 1) fit.den (by decide)
    · by_cases zero : e.val.toNat = 0
      · rw [zero, Nat.pow_zero, Nat.mul_one, Nat.mul_comm]
        exact below (k := 1) fit.den (by decide)
      · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero zero
        rw [hp, Nat.succ_sub_one] at least
        rw [hp]
        refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_le_of_lt least b0)
        calc 2 * (d * 2 ^ (p + 1)) = d * 4 * 2 ^ p := by ring
          _ ≤ d * 2 ^ 53 * 2 ^ p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d (by decide))
  apply WP.spec_bind (nearest_spec ht hv positive
    (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide))))
    (by rw [Nat.mul_comm]; exact b1) wide)
  rintro q ⟨q0, hq⟩
  have held : q.val.toNat ≤ 2 ^ 53 := by
    rw [hq]
    refine Nat.le_trans (nearest_le _ _) ?_
    exact Nat.succ_le_of_lt <| (Nat.div_lt_iff_lt_mul positive).mpr (by rw [Nat.mul_comm (2 ^ 53)]; exact small)
  have ceiling : q.val < 1329227995784915872903807060280344576 := by
    have cast := Int.toNat_of_nonneg q0
    rw [← cast]
    exact Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt held (by decide))
  apply WP.spec_bind (small_spec q q0 ceiling)
  intro b hb
  have last : q.val.toNat * 2 ^ e.val.toNat < top := by
    rcases at_.least with zero | least
    · rw [zero, Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_of_le_of_lt held (Nat.lt_of_lt_of_le
        (Nat.pow_lt_pow_right (by decide) (by decide : 53 < 54)) (top_ge (by decide)))
    · by_cases zero : e.val.toNat = 0
      · rw [zero, Nat.pow_zero, Nat.mul_one]
        exact Nat.lt_of_le_of_lt held (Nat.lt_of_lt_of_le
          (Nat.pow_lt_pow_right (by decide) (by decide : 53 < 54)) (top_ge (by decide)))
      · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero zero
        rw [hp, Nat.succ_sub_one] at least
        rw [hp]
        refine Nat.lt_of_le_of_lt ?_ b1
        calc q.val.toNat * 2 ^ (p + 1) ≤ 2 ^ 53 * 2 ^ (p + 1) := Nat.mul_le_mul_right _ held
          _ = 1 * 2 ^ 53 * 2 ^ p * 2 := by ring
          _ ≤ d * 2 ^ 53 * 2 ^ p * 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pos))
          _ ≤ n * NumberKey.denominator * 2 := Nat.mul_le_mul_right _ least
  apply WP.spec_mono (doubled_spec hb e last)
  intro r hr
  rw [NumberKey.roundedUnits]
  rw [same, ← hq]
  exact hr

theorem same_spec {a b : Big} {m n : Nat} (ha : Is a m) (hb : Is b n) :
    same a b ⦃ r => r = (m == n) ⦄ := by
  rw [same]
  apply WP.spec_bind (less_spec ha hb)
  rintro _ rfl
  by_cases lt : m < n
  · rw [decide_eq_true lt, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt)]
    simp only [↓reduceIte]
    exact (WP.spec_ok _).mpr rfl
  · rw [decide_eq_false lt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (less_spec hb ha)
    rintro _ rfl
    rw [WP.spec_ok]
    by_cases gt : n < m
    · rw [decide_eq_true gt, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt gt)]
      decide
    · rw [decide_eq_false gt, beq_iff_eq.mpr (Nat.le_antisymm (Nat.not_lt.mp gt) (Nat.not_lt.mp lt))]
      decide

end seedbed_typescript.check.number_key.rounding
