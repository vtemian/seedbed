import Aeneas
import SeedbedPython.Funs
import Spec.Lexical.Names
open Aeneas Aeneas.Std Result

namespace Spec.Lexical

theorem name_start_low (c : Nat) (h : c < 128) :
    name_start c = (between 'a' 'z' c || between 'A' 'Z' c || is '_' c) := by
  simp [name_start, Nat.not_le.2 h]

theorem name_continue_low (c : Nat) (h : c < 128) :
    name_continue c = (name_start c || between '0' '9' c) := by
  simp [name_continue, Nat.not_le.2 h]

theorem digit_eq (x : Nat) : between '0' '9' x = decide (48 ≤ x ∧ x ≤ 57) := by
  simp [between]

end Spec.Lexical

namespace seedbed_python.lexer.name

theorem is_name_start_eq (byte : U8) :
    cursor.is_name_start byte ⦃ b => b = (Spec.Lexical.between 'a' 'z' byte.val ||
      Spec.Lexical.between 'A' 'Z' byte.val || Spec.Lexical.is '_' byte.val) ⦄ := by
  unfold cursor.is_name_start
  generalize hx : byte.val = x
  repeat' split
  all_goals simp only [WP.spec_ok]
  all_goals first
    | (have h95 : x = 95 := by
         subst hx
         rfl
       subst h95
       decide)
    | (rename_i hne
       have : x ≠ 95 := fun h => hne (UScalar.eq_of_val_eq (hx.trans h))
       simp [Spec.Lexical.between, Spec.Lexical.is]
       scalar_tac)
    | (simp [Spec.Lexical.between, Spec.Lexical.is]
       scalar_tac)

theorem is_name_continue_eq (byte : U8) :
    cursor.is_name_continue byte ⦃ b => b = (Spec.Lexical.between 'a' 'z' byte.val ||
      Spec.Lexical.between 'A' 'Z' byte.val || Spec.Lexical.is '_' byte.val ||
      Spec.Lexical.between '0' '9' byte.val) ⦄ := by
  unfold cursor.is_name_continue
  step with is_name_start_eq as ⟨b, hb⟩
  split
  · simp only [WP.spec_ok]
    rw [← hb, ‹b = true›]
    rfl
  · have hb' : b = false := by simpa using ‹¬ b = true›
    rw [← hb, hb', Bool.false_or, Spec.Lexical.digit_eq]
    clear hb
    unfold cursor.is_digit
    split
    · split
      · rw [WP.spec_ok]
        rw [eq_comm, decide_eq_true_iff]
        constructor <;> scalar_tac
      · rw [WP.spec_ok]
        rw [eq_comm, decide_eq_false_iff_not]
        scalar_tac
    · rw [WP.spec_ok]
      rw [eq_comm, decide_eq_false_iff_not]
      scalar_tac

def continuationClass (b : Nat) : U8 :=
  if b < 128 then (if Spec.Lexical.name_continue b then 1#u8 else 0#u8) else 2#u8

theorem continuation_table : CONTINUATION_CLASS.val =
    (List.range 256).map continuationClass := by
  decide +kernel

theorem continuation_class_eq (byte : U8) :
    continuation_class byte = ok (continuationClass byte.val) := by
  have hb : byte.val < 256 := by scalar_tac
  simp only [continuation_class, lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq,
    core.convert.num.FromUsizeU8.from_val_eq, continuation_table]
  simp [hb]

theorem ascii_continue_eq (byte : U8) (h : byte.val < 128) :
    cursor.is_name_continue byte = ok (Spec.Lexical.name_continue byte.val) := by
  have hb := is_name_continue_eq byte
  rw [Spec.Lexical.name_continue_low _ h, Spec.Lexical.name_start_low _ h]
  generalize cursor.is_name_continue byte = m at hb ⊢
  cases m with
  | ret b =>
    rw [WP.spec_ok] at hb
    rw [hb]
  | vis i k => exact ((WP.spec_vis i k).mp hb).elim
  | div => exact (WP.spec_div.mp hb).elim

end seedbed_python.lexer.name
