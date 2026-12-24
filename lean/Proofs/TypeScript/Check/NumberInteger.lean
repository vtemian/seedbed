import Proofs.TypeScript.Check.NumberRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key

open Spec.TypeScript Spec.TypeScript.Full

theorem capped_step {v f d c : Nat} (hv : v ≤ c) (hf : f ≤ 16) (hd : d < 16) :
    v * f + d ≤ c * 16 + 16 := by
  have := Nat.mul_le_mul hv hf
  scalar_tac

theorem integer_loop_spec (src : Slice U8) (stop : Usize) (factor : I128) (c : Nat)
    {limit_ : big.Big} (hl : big.Is limit_ c) (hc : c * 16 + 16 < big.top)
    (within : stop.val ≤ src.val.length) (f0 : 0 ≤ factor.val) (f1 : factor.val ≤ 16) (fuel : Nat) :
    ∀ (v : big.Big) (n : Nat) (i : Usize), big.Is v n → n ≤ c → stop.val - i.val ≤ fuel →
      integer_loop src stop factor limit_ v i ⦃ r => big.Is r ((kept src i.val stop.val).foldl
        (fun n d => min c (n * factor.val.toNat + (hexDigit d).getD 0)) n) ∧
        (kept src i.val stop.val).foldl
          (fun n d => min c (n * factor.val.toNat + (hexDigit d).getD 0)) n ≤ c ⦄ := by
  induction fuel with
  | zero =>
    intro v n i hv low left
    rw [integer_loop.eq_def, ite_eq_right (by clear hv hl hc; scalar_tac), WP.spec_ok,
      kept_done (by clear hv hl hc; scalar_tac)]
    exact ⟨hv, low⟩
  | succ fuel ih =>
    intro v n i hv low left
    rw [integer_loop.eq_def]
    by_cases more : i < stop
    · rw [ite_eq_left more]
      have lt : i.val < stop.val := more
      have inside := Nat.lt_of_lt_of_le lt within
      apply WP.spec_bind (read_spec inside)
      intro x hx
      rw [kept_step lt within hx]
      have grow : (if (x != 95#u8) = true then do
            let i3 ← digit x
            let value2 ← big.scaled v factor i3
            let b ← big.less limit_ value2
            if b = true then big.scaled limit_ 1#i128 0#i128 else ok value2
          else ok v) ⦃ r => big.Is r (if x.val = 95 then n
            else min c (n * factor.val.toNat + (hexDigit x.val).getD 0)) ⦄ := by
        by_cases bar : x = 95#u8
        · rw [bar]
          exact (WP.spec_ok _).mpr hv
        · have other : x.val ≠ 95 := by clear hx hv hl hc ih; scalar_tac
          rw [ite_eq_left (bne_iff_ne.mpr bar), ite_eq_right other]
          apply WP.spec_bind (digit_spec x)
          rintro d ⟨d0, hd, d1⟩
          have hf : factor.val.toNat ≤ 16 := by clear hx hv hl hc ih; scalar_tac
          have fits : n * factor.val.toNat + d.val.toNat < big.top := by
            rw [hd]
            exact Nat.lt_of_le_of_lt (capped_step low hf (value_lt _)) hc
          apply WP.spec_bind (big.scaled_spec hv factor d
            ⟨f0, Int.lt_of_le_of_lt f1 (by decide)⟩ ⟨d0, Int.lt_trans d1 (by decide)⟩ fits)
          intro v2 h2
          rw [hd] at h2
          change big.Is v2 (n * factor.val.toNat + (hexDigit x.val).getD 0) at h2
          apply WP.spec_bind (big.less_spec hl h2)
          intro over eq
          rw [eq]
          by_cases gt : c < n * factor.val.toNat + (hexDigit x.val).getD 0
          · rw [decide_eq_true gt, ite_eq_left rfl, Nat.min_eq_left (Nat.le_of_lt gt)]
            exact rounding.copy_spec hl (Nat.lt_of_le_of_lt
              (Nat.le_trans (Nat.le_mul_of_pos_right c (by decide)) (Nat.le_add_right _ _)) hc)
          · rw [decide_eq_false gt, ite_eq_right Bool.false_ne_true,
              Nat.min_eq_right (Nat.not_lt.mp gt), WP.spec_ok]
            exact h2
      apply WP.spec_bind grow
      intro v1 h1
      apply WP.spec_bind (next_spec inside)
      intro j hj
      have next := ih v1 _ j h1 (by
        split
        · exact low
        · exact Nat.min_le_left _ _) (by clear hx hv hl hc ih h1; scalar_tac)
      rw [hj] at next
      by_cases bar : x.val = 95
      · rw [ite_eq_left bar] at next ⊢
        exact next
      · rw [ite_eq_right bar] at next ⊢
        rw [List.foldl_cons]
        exact next
    · rw [ite_eq_right more, WP.spec_ok, kept_done (Nat.not_lt.mp more)]
      exact ⟨hv, low⟩

theorem integer_spec {src : Slice U8} {span : text.Span} {factor : I128}
    (within : span.stop.val ≤ src.val.length) (f0 : 0 ≤ factor.val) (f1 : factor.val ≤ 16) :
    integer src span factor ⦃ r => big.Is r (NumberKey.readDigits factor.val.toNat
      (2 ^ NumberKey.widest) (kept src span.start.val span.stop.val)) ∧
      NumberKey.readDigits factor.val.toNat (2 ^ NumberKey.widest)
        (kept src span.start.val span.stop.val) ≤ 2 ^ NumberKey.widest ⦄ := by
  rw [integer]
  apply WP.spec_bind rounding.one_spec
  intro one h1
  have power : (1024#i128).val.toNat = NumberKey.widest := rfl
  have room : 2 ^ NumberKey.widest * 16 + 16 < big.top := by
    refine Nat.lt_of_lt_of_le ?_ (rounding.top_ge (k := NumberKey.widest + 6) (by decide))
    rw [Nat.pow_add]
    have := Nat.two_pow_pos NumberKey.widest
    generalize 2 ^ NumberKey.widest = p at *
    scalar_tac
  have spec := big.doubled_spec h1 1024#i128 (by
    rw [power, Nat.one_mul]
    exact Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide)) (Nat.le_add_right _ _)) room)
  rw [power, Nat.one_mul] at spec
  apply WP.spec_bind spec
  intro limit_ hl
  apply WP.spec_bind (big.small_spec 0#i128 (by decide) (by decide))
  intro v hv
  exact integer_loop_spec src span.stop factor _ hl room within f0 f1 _ v 0 span.start hv
    (Nat.zero_le _) (Nat.le_refl _)

theorem whole_fits {n : Nat} (le : n ≤ 2 ^ NumberKey.widest) : rounding.Fits n 1 := by
  refine ⟨?_, ?_, by decide⟩
  · exact Nat.lt_of_le_of_lt le (Nat.pow_lt_pow_right (by decide) (by decide))
  · exact Nat.one_lt_two_pow (by decide)

end seedbed_typescript.check.number_key
