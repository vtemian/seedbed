import Proofs.CheckEscapeLeaf
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def EscEq : check.Escape → Spec.Check.Esc → Prop
  | .Next n, .next m => n.val = m
  | .Invalid, .invalid => True
  | _, _ => False

theorem hexRun_zero (src : List Nat) (f stop : Nat) : Spec.Check.hexRun src f stop 0 = true := by
  simp [Spec.Check.hexRun]

theorem hexRun_succ (src : List Nat) (f stop c : Nat) :
    Spec.Check.hexRun src f stop (c + 1) =
      ((decide (f < stop) && Spec.Check.isHex (Spec.Check.byteAt src f)) &&
        Spec.Check.hexRun src (f + 1) stop c) := by
  unfold Spec.Check.hexRun
  rw [List.range_succ_eq_map]
  simp only [List.all_cons, List.all_map, Function.comp_def, Nat.add_zero]
  congr 1
  apply List.all_congr rfl
  intro o
  rw [show f + o.succ = f + 1 + o by scalar_tac]

theorem hexRun_true_le (src : List Nat) (stop : Nat) :
    ∀ c f, Spec.Check.hexRun src f stop c = true → 0 < c → f + c ≤ stop := by
  intro c
  induction c with
  | zero => intro f _ h; exact absurd h (by decide)
  | succ c ih =>
    intro f h _
    rw [hexRun_succ] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases c with
    | zero => scalar_tac
    | succ c =>
      have := ih (f + 1) h.2 (by scalar_tac)
      scalar_tac

theorem hex_loop_eq (source : Slice U8) (e count : Usize) (n : Nat) :
    ∀ (pos offset : Usize), count.val - offset.val = n → offset.val ≤ count.val →
    check.hex_run_loop source e count pos offset ⦃ r =>
      r = Spec.Check.hexRun (parser.specSrc source) pos.val e.val (count.val - offset.val) ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro pos offset hn ho
  unfold check.hex_run_loop
  split
  next hlt =>
    rw [show count.val - offset.val = (count.val - offset.val - 1) + 1 by scalar_tac, hexRun_succ]
    split
    next hge =>
      simp only [WP.spec_ok]
      have : ¬ pos.val < e.val := by scalar_tac
      simp [this]
    next hge =>
      step with byte_at_eq source pos as ⟨i, hi⟩
      step with is_hex_digit_eq as ⟨b, hb⟩
      have hlt' : pos.val < e.val := by scalar_tac
      split
      next hbt =>
        step as ⟨pos1, hpos1⟩
        step as ⟨offset1, hoff1⟩
        step with ih _ (by scalar_tac) pos1 offset1 rfl (by scalar_tac) as ⟨r, hr⟩
        have hb2 : Spec.Check.isHex (Spec.Check.byteAt (parser.specSrc source) pos.val) = true := by
          rw [← hi, ← hb]; exact hbt
        have e1 : count.val - offset1.val = count.val - offset.val - 1 := by scalar_tac
        rw [e1, hpos1] at hr
        rw [hr]
        simp [hlt', hb2]
      next hbt =>
        simp only [WP.spec_ok]
        have hb2 : Spec.Check.isHex (Spec.Check.byteAt (parser.specSrc source) pos.val) = false := by
          rw [← hi, ← hb]; simpa using hbt
        simp [hb2]
  next hge =>
    simp only [WP.spec_ok]
    have : count.val - offset.val = 0 := by scalar_tac
    rw [this, hexRun_zero]

theorem hex_run_eq (source : Slice U8) (from_ e count : Usize) :
    check.hex_run source from_ e count ⦃ r =>
      r = Spec.Check.hexRun (parser.specSrc source) from_.val e.val count.val ⦄ := by
  unfold check.hex_run
  step with hex_loop_eq source e count _ from_ 0#usize rfl (by scalar_tac) as ⟨r, hr⟩
  simpa using hr

theorem unicode_range_ok_eq (source : Slice U8) (from_ : Usize) :
    check.unicode_range_ok source from_ ⦃ r =>
      r = Spec.Check.unicodeRangeOk (parser.specSrc source) from_.val ⦄ := by
  unfold check.unicode_range_ok
  step with byte_plus_eq source from_ 2#usize as ⟨third, h3⟩
  step with byte_at_eq source from_ as ⟨i, hi⟩
  unfold Spec.Check.unicodeRangeOk
  split
  next h0 =>
    step with byte_plus_eq source from_ 1#usize as ⟨i1, h1⟩
    split
    next h1' =>
      split
      next h30 =>
        simp only [WP.spec_ok]
        have a0 : Spec.Check.byteAt (parser.specSrc source) from_.val = 48 := by rw [← hi]; simp_all
        have a1 : Spec.Check.byteAt (parser.specSrc source) (from_.val + 1) = 48 := by
          rw [← h1]; simp_all
        have a2 : Spec.Check.byteAt (parser.specSrc source) (from_.val + 2) = 48 := by
          rw [← h3]; simp_all
        simp [a0, a1, a2]
      next h30 =>
        split
        next h31 =>
          step with byte_plus_eq source from_ 3#usize as ⟨i2, h2⟩
          have a0 : Spec.Check.byteAt (parser.specSrc source) from_.val = 48 := by rw [← hi]; simp_all
          have a1 : Spec.Check.byteAt (parser.specSrc source) (from_.val + 1) = 48 := by
            rw [← h1]; simp_all
          have a2 : Spec.Check.byteAt (parser.specSrc source) (from_.val + 2) = 49 := by
            rw [← h3]; simp_all
          simp only [a0, a1, a2, beq_self_eq_true, Bool.true_and]
          by_cases hh : i2 = 48#u8
          · have : Spec.Check.byteAt (parser.specSrc source) (from_.val + 3) = 48 := by
              rw [← h2]; simp_all
            simp [hh, this]
          · have : Spec.Check.byteAt (parser.specSrc source) (from_.val + 3) ≠ 48 := by
              rw [← h2]; intro e; apply hh; rw [u8_eq_iff]; simpa using e
            simp [hh, this]
        next h31 =>
          simp only [WP.spec_ok]
          have a2 : Spec.Check.byteAt (parser.specSrc source) (from_.val + 2) ≠ 48 ∧
              Spec.Check.byteAt (parser.specSrc source) (from_.val + 2) ≠ 49 := by
            rw [← h3]
            constructor <;> intro e <;> [apply h30; apply h31] <;> rw [u8_eq_iff] <;> simpa using e
          simp [a2.1, a2.2]
    next h1' =>
      simp only [WP.spec_ok]
      have a1 : Spec.Check.byteAt (parser.specSrc source) (from_.val + 1) ≠ 48 := by
        rw [← h1]; intro e; apply h1'; rw [u8_eq_iff]; simpa using e
      simp [a1]
  next h0 =>
    simp only [WP.spec_ok]
    have a0 : Spec.Check.byteAt (parser.specSrc source) from_.val ≠ 48 := by
      rw [← hi]; intro e; apply h0; rw [u8_eq_iff]; simpa using e
    simp [a0]

end seedbed_python.checkpass
