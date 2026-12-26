import NativeAscii
import Proofs.Lexical.LineTokens

open Aeneas Aeneas.Std Result seedbed_python.lexer
open NativeAscii Proofs.Lexical.Lines Spec.Lexical Proofs.Lexical.Re

namespace NativeLines

def blank (n : Nat) : Bool := Nat.beq n 32 || Nat.beq n 9 || Nat.beq n 12

theorem isBlank (n : Nat) (h : Nat.ble n 255 = true) (v : Bool)
    (same : v = blank n) : agrees cursor.is_blank n h v := by
  unfold agrees cursor.is_blank
  simp only [cursor.FORM_FEED, u8_eq_iff, toByte_val, blank] at *
  split <;> simp_all
  split <;> simp_all
  rw [Bool.eq_iff_iff]
  simp_all

theorem startsGap (n : Nat) (h : Nat.ble n 255 = true) (v : Bool)
    (same : v = (blank n || Nat.beq n 92)) : agrees cursor.starts_gap n h v := by
  apply WP.spec_mono (starts_gap_eq _)
  intro x hx
  rw [hx, same, whitespace_eq, toByte_val]
  rfl

def width (a b : Nat) : Nat :=
  cond (Nat.beq a 13 && Nat.beq b 10) 2 (cond (Nat.beq a 10 || Nat.beq a 13) 1 0)

def readsWidth (source : Slice U8) (pos : Usize) (v : Nat) : Prop :=
  cursor.line_end_width source pos ⦃ r => r.val = v ⦄

theorem widthAt (source : Slice U8) (pos : Usize) (v : Nat)
    (same : v = width (readByte (sourceBytes source) pos.val)
      (readByte (sourceBytes source) (pos.val + 1))) : readsWidth source pos v := by
  apply WP.spec_mono (line_end_width_eq _ _)
  intro r hr
  rw [hr, newline_at, same]
  unfold width sourceBytes readByte
  generalize seedbed_python.parser.specSrc source = s
  generalize s.getD pos.val 0 = a
  generalize s.getD (pos.val + 1) 0 = b
  by_cases ha : a = 13 <;> by_cases hb : b = 10 <;> by_cases hc : a = 10 <;> simp_all

def ends (n : Nat) : Bool := Nat.beq n 10 || Nat.beq n 13

theorem ends_eq (n : Nat) : ends n = line_end n := rfl

theorem comment_length (s : List Nat) (i k : Nat) (lo : i ≤ k)
    (bound : i < k → k ≤ s.length)
    (before : ∀ j, i ≤ j → j < k → ends (readByte s j) = false)
    (after : k < s.length → ends (readByte s k) = true) :
    i + ((s.drop i).takeWhile fun b => !line_end b).length = k := by
  rcases Nat.eq_or_lt_of_le lo with h | h
  · subst i
    rcases Nat.lt_or_ge k s.length with g | g
    · have e := after g
      rw [ends_eq, readByte] at e
      rw [drop_cons_getD _ _ g, List.takeWhile_cons_of_neg (by simp only [e, Bool.not_true]; decide)]
      rfl
    · rw [List.drop_eq_nil_of_le g]
      rfl
  · have e := before i (Nat.le_refl _) h
    rw [ends_eq, readByte] at e
    rw [drop_cons_getD _ _ (Nat.lt_of_lt_of_le h (bound h)),
      List.takeWhile_cons_of_pos (by simp only [e, Bool.not_false]), List.length_cons, Nat.add_succ, ← Nat.succ_add]
    exact comment_length s (i+1) k h (fun _ => bound h)
      (fun j hj => before j (Nat.le_of_succ_le hj)) after
termination_by k - i
decreasing_by scalar_decr_tac

def readsComment (source : Slice U8) (pos : Usize) (v : Nat) : Prop :=
  cursor.scan_comment source pos ⦃ r => r.val = v ⦄

theorem commentAt (source : Slice U8) (pos : Usize) (k : Nat)
    (lo : Nat.ble pos.val k = true)
    (bound : Nat.ble (pos.val + 1) k = true → Nat.ble k (sourceBytes source).length = true)
    (before : ∀ j, Nat.ble pos.val j = true → Nat.ble (j + 1) k = true →
        ends (readByte (sourceBytes source) j) = false)
    (after : Nat.ble (k + 1) (sourceBytes source).length = true →
        ends (readByte (sourceBytes source) k) = true) :
    readsComment source pos k := by
  apply WP.spec_mono (scan_comment_loop_eq source pos)
  intro r hr
  rw [hr]
  simp only [Nat.ble_eq] at lo bound before after
  exact comment_length _ _ _ lo bound before after

end NativeLines
