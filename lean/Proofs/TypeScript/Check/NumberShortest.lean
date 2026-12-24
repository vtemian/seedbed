import Proofs.TypeScript.Check.NumberRounding
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key.rounding

open big Spec.TypeScript.Full

def Under (u : Nat) (t : Int) : Prop :=
  u * down t < NumberKey.denominator * up t

theorem Under.reach {u k : Nat} {t : Int} (h : Under u t) (le : k ≤ 17) :
    Reach u (t - (k : Int)) := by
  unfold Reach
  have exponents : (-(t - (k : Int))).toNat + t.toNat = (-t).toNat + ((t - (k : Int)).toNat + k) := by
    scalar_tac
  have powers : down (t - (k : Int)) * up t = down t * (up (t - (k : Int)) * 10 ^ k) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, exponents]
  have pos : 0 < up t := ten_pos _
  have small : 10 ^ k ≤ 2 ^ 60 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) le) (by decide)
  refine Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := up t) ?_)
    (Nat.mul_le_mul_left _ small)
  calc u * down (t - (k : Int)) * up t
      = u * down t * (up (t - (k : Int)) * 10 ^ k) := by
        rw [Nat.mul_assoc, powers, Nat.mul_assoc]
    _ < NumberKey.denominator * up t * (up (t - (k : Int)) * 10 ^ k) :=
        Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (ten_pos _) (ten_pos _))
    _ = NumberKey.denominator * up (t - (k : Int)) * 10 ^ k * up t := by ring

theorem best_room {u : Nat} {s : Int} (reach : Reach u s) : best u s ≤ 2 ^ 61 :=
  Nat.le_trans (best_le reach) (Nat.pow_le_pow_right (by decide) (by decide))

theorem before_spec {s : I128} (h : Near s.val) : (s - 1#i128) ⦃ r => r.val = s.val - 1 ⦄ := by
  have a := h.1
  have b := h.2
  step as ⟨r, hr⟩
  exact hr

theorem spent_spec {n : Nat} {fuel : I32} (h : fuel.val = (n + 1 : Nat)) :
    (fuel - 1#i32) ⦃ r => r.val = n ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, h]
  scalar_tac

theorem closest_eq (u : Nat) (s : Int) : NumberKey.closest u s = best u s := by
  rw [NumberKey.closest, NumberKey.ratio]

abbrev Found (v s : I128) (r : Nat × Int) : Prop := Shown v s r.1 r.2

theorem shortest_loop_spec {target : Big} {u : Nat} (h : Units target u) {t : Int}
    (under : Under u t) (low : -400 ≤ t) (high : t ≤ 450) (n : Nat) :
    ∀ (k : Nat) (s : I128) (fuel : I32), fuel.val = n → k + n ≤ 17 → s.val = t - (k : Int) →
      shortest_loop target s fuel ⦃ r => Found r.1 r.2
        (NumberKey.search (NumberKey.candidate u) (NumberKey.closest u) n s.val) ⦄ := by
  induction n with
  | zero =>
    intro k s fuel hf room hs
    have near : Near s.val := by
      rw [hs]
      constructor <;> scalar_tac
    have reach : Reach u s.val := by
      rw [hs]
      exact under.reach (Nat.le_trans (Nat.le_add_right _ _) room)
    rw [shortest_loop.eq_def, ite_eq_right (by scalar_tac)]
    apply WP.spec_bind (closest_spec h near reach)
    rintro v ⟨v0, hv⟩
    have wide : v.val.toNat ≤ 2 ^ 61 := by
      rw [hv]
      exact best_room reach
    rw [NumberKey.search, WP.spec_ok]
    exact ⟨v0, wide, near, hv.trans (closest_eq u s.val).symm, rfl⟩
  | succ n ih =>
    intro k s fuel hf room hs
    have near : Near s.val := by
      rw [hs]
      constructor <;> scalar_tac
    have reach : Reach u s.val := by
      rw [hs]
      exact under.reach (Nat.le_trans (Nat.le_add_right _ _) room)
    rw [shortest_loop.eq_def, ite_eq_left (by scalar_tac)]
    apply WP.spec_bind (candidate_spec h near reach)
    intro found hfound
    rw [NumberKey.search]
    cases found with
    | some v =>
      obtain ⟨m, eq, shown⟩ := hfound
      rw [eq]
      exact (WP.spec_ok _).mpr shown
    | none =>
      rw [show NumberKey.candidate u s.val = none from hfound]
      apply WP.spec_bind (before_spec near)
      intro s1 hs1
      apply WP.spec_bind (spent_spec hf)
      intro fuel1 hf1
      have spec := ih (k + 1) s1 fuel1 hf1 (by rw [Nat.add_assoc, Nat.add_comm 1]; exact room)
        (by rw [hs1, hs]; scalar_tac)
      rw [hs1] at spec
      exact spec

theorem shortest_spec {target : Big} {u : Nat} (h : Units target u) {s : I128}
    (under : Under u (s.val + 1)) (low : -400 ≤ s.val + 1) (high : s.val + 1 ≤ 450) :
    shortest target s ⦃ r => Found r.value r.scale (NumberKey.shortest u 16 s.val) ⦄ := by
  rw [shortest, NumberKey.shortest]
  apply WP.spec_bind (shortest_loop_spec h under low high 16 1 s 16#i32 rfl (Nat.le_refl _)
    (by scalar_tac))
  rintro ⟨v, i⟩ shown
  exact (WP.spec_ok _).mpr shown

theorem text_length {n k : Nat} (pos : 0 < k) :
    (NumberKey.decimalText n).length ≤ k ↔ n < 10 ^ k := by
  unfold NumberKey.decimalText
  rw [List.length_map]
  exact Nat.length_repr_le_iff pos

theorem text_exact {n k : Nat} (over : n < 10 ^ k) (pos : 0 < k)
    (least : k = 1 ∨ 10 ^ (k - 1) ≤ n) : (NumberKey.decimalText n).length = k := by
  have le := (text_length pos).mpr over
  refine Nat.le_antisymm le ?_
  have one : 0 < (NumberKey.decimalText n).length := by
    unfold NumberKey.decimalText
    rw [List.length_map]
    exact Nat.length_repr_pos
  rcases least with rfl | least
  · exact one
  · by_cases lt : (NumberKey.decimalText n).length < k
    · have := (text_length (n := n) (k := k - 1) (by scalar_tac)).mp (by scalar_tac)
      exact absurd this (Nat.not_lt.mpr least)
    · exact Nat.not_lt.mp lt

theorem length_loop_spec {b : Big} {n : Nat} (h : Is b n) (hn : n < 2 ^ NumberKey.ceiling) (fuel : Nat) :
    ∀ (limit : Big) (count : I128), 0 < count.val → count.val.toNat + fuel ≤ 3000 →
      Is limit (10 ^ count.val.toNat) → n < 10 ^ (count.val.toNat + fuel) →
      (count.val.toNat = 1 ∨ 10 ^ (count.val.toNat - 1) ≤ n) →
      length_loop b limit count ⦃ r => 0 ≤ r.val ∧
        r.val.toNat = (NumberKey.decimalText n).length ⦄ := by
  induction fuel with
  | zero =>
    intro limit count pos room hl reach least
    rw [length_loop.eq_def]
    apply WP.spec_bind (less_spec h hl)
    rintro _ rfl
    rw [decide_eq_true (by exact reach)]
    simp only [↓reduceIte]
    refine (WP.spec_ok _).mpr ⟨Int.le_of_lt pos, (text_exact reach ?_ least).symm⟩
    clear reach least hl
    scalar_tac
  | succ fuel ih =>
    intro limit count pos room hl reach least
    rw [length_loop.eq_def]
    apply WP.spec_bind (less_spec h hl)
    rintro _ rfl
    have some_ : 0 < count.val.toNat := by
      clear reach least hl ih
      scalar_tac
    by_cases over : n < 10 ^ count.val.toNat
    · rw [decide_eq_true over]
      simp only [↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨Int.le_of_lt pos, (text_exact over some_ least).symm⟩
    · rw [decide_eq_false over]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have under := Nat.not_lt.mp over
      have wide : 10 ^ count.val.toNat * 10 < 2 ^ (NumberKey.ceiling + 4) :=
        scaled_lt (b := 4) (Nat.lt_of_le_of_lt under hn) (by decide) (by decide)
      apply WP.spec_bind (scaled_spec hl 10#i128 0#i128 ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ (fits_top wide (by decide)))
      intro limit1 hl1
      have next_ : (count + 1#i128) ⦃ r => r.val = count.val + 1 ⦄ := by
        clear reach least hl ih over under wide hl1
        step as ⟨r, hr⟩
        exact hr
      apply WP.spec_bind next_
      intro count1 hc
      have next : count1.val.toNat = count.val.toNat + 1 := by
        rw [hc]
        exact Int.toNat_add (Int.le_of_lt pos) (by decide)
      apply ih limit1 count1
      · rw [hc]
        exact Int.add_pos_of_pos_of_nonneg pos (by decide)
      · rw [next, Nat.add_assoc, Nat.add_comm 1]
        exact room
      · rw [next, Nat.pow_succ]
        exact hl1
      · rw [next, Nat.add_assoc, Nat.add_comm 1]
        exact reach
      · rw [next]
        exact Or.inr under

theorem length_spec {b : Big} {n : Nat} (h : Is b n) (hn : n < 2 ^ NumberKey.ceiling) :
    length b ⦃ r => 0 ≤ r.val ∧ r.val.toNat = (NumberKey.decimalText n).length ⦄ := by
  rw [length]
  apply WP.spec_bind (small_spec 10#i128 (by decide) (by decide))
  intro limit hl
  apply length_loop_spec h hn NumberKey.ceiling limit 1#i128 (by decide) (by decide) hl _ (Or.inl rfl)
  refine Nat.lt_of_lt_of_le hn ?_
  exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) NumberKey.ceiling)
    (Nat.pow_le_pow_right (by decide) (by decide))

end seedbed_typescript.check.number_key.rounding
