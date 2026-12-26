import Proofs.Cursor
import Proofs.Lexical.NameClass
import Proofs.Lexical.NumberScan
open Aeneas Aeneas.Std Result seedbed_python.lexer

namespace NativeAscii

def toByte (n : Nat) (bounded : Nat.ble n 255 = true) : U8 :=
  U8.ofNat n (Nat.le_of_ble_eq_true bounded)

theorem toByte_val (n : Nat) (bounded : Nat.ble n 255 = true) :
    (toByte n bounded).val = n :=
  UScalar.ofNatCore_val_eq _

def agrees (op : U8 → Result Bool) (n : Nat) (h : Nat.ble n 255 = true) (v : Bool) : Prop :=
  op (toByte n h) ⦃ r => r = v ⦄

theorem byte_eq (a b : U8) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem lineEnd (n : Nat) (h : Nat.ble n 255 = true) (v : Bool)
    (same : v = (Nat.beq n 10 || Nat.beq n 13)) : agrees cursor.is_line_end n h v := by
  apply WP.spec_mono (cursor.is_line_end_val _)
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simpa [same, byte_eq, toByte_val] using hx

def within (lo hi n : Nat) : Bool := Nat.ble lo n && Nat.ble n hi

def alphabetic (n : Nat) : Bool := within 97 122 n || within 65 90 n

theorem digit (n : Nat) (h : Nat.ble n 255 = true) (v : Bool)
    (same : v = within 48 57 n) : agrees cursor.is_digit n h v := by
  apply WP.spec_mono (number.is_digit_eq _)
  intro x hx
  rw [hx, same, Bool.eq_iff_iff]
  simp [Proofs.Lexical.Model.dec_digit, Spec.Lexical.between, within, toByte_val]

theorem nameStart (n : Nat) (h : Nat.ble n 255 = true) (v : Bool)
    (same : v = (alphabetic n || Nat.beq n 95)) : agrees cursor.is_name_start n h v := by
  apply WP.spec_mono (name.is_name_start_eq _)
  intro x hx
  rw [hx, same, Bool.eq_iff_iff]
  simp [alphabetic, Spec.Lexical.between, Spec.Lexical.is, within, toByte_val]

theorem nameContinue (n : Nat) (h : Nat.ble n 255 = true) (v : Bool)
    (same : v = (alphabetic n || within 48 57 n || Nat.beq n 95)) :
    agrees cursor.is_name_continue n h v := by
  apply WP.spec_mono (name.is_name_continue_eq _)
  intro x hx
  rw [hx, same, Bool.eq_iff_iff]
  simp [alphabetic, Spec.Lexical.between, Spec.Lexical.is, within, toByte_val,
    or_left_comm, or_comm]

def readByte (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

theorem readNil (i : Nat) : readByte [] i = 0 := by simp [readByte]

theorem readHead (x : Nat) (xs : List Nat) : readByte (x :: xs) 0 = x := rfl

theorem readTail (x : Nat) (xs : List Nat) (i : Nat) :
    readByte (x :: xs) (i + 1) = readByte xs i := rfl

def sourceBytes (source : Slice U8) := seedbed_python.parser.specSrc source

def reads (source : Slice U8) (pos : Usize) (v : Nat) : Prop :=
  cursor.byte_at source pos ⦃ r => r.val = v ⦄

theorem byteAt (source : Slice U8) (pos : Usize) (v : Nat)
    (same : v = readByte (sourceBytes source) pos.val) : reads source pos v := by
  subst v
  exact name.byte_at_getD source pos

end NativeAscii
