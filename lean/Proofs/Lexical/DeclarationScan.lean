import Proofs.Lexical.DeclarationLists
import Proofs.Lexical.SourceText
import Proofs.Lexical.NumberScan
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.parser

theorem u8_eq_iff (b c : U8) : b = c ↔ b.val = c.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem drop_cons_getD (s : List Nat) (i : Nat) (h : i < s.length) :
    s.drop i = s.getD i 0 :: s.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, h]

theorem specSrc_length (source : Slice U8) : (specSrc source).length = source.length := by
  simp [specSrc]

theorem index_getD (source : Slice U8) (j : Usize) (h : j.val < source.length) :
    Slice.index_usize source j ⦃ x => x.val = (specSrc source).getD j.val 0 ⦄ := by
  apply WP.spec_mono (Slice.index_usize_spec source j h)
  intro x hx
  have h' : j.val < source.val.length := by scalar_tac
  rw [hx]
  simp [specSrc, List.getD_eq_getElem?_getD, h']

def runP : encoding.Run → Nat → Bool
  | .LineBlank => whitespace
  | .SpaceOrTab => oneOf " \t"
  | .EncodingName => encoding_name_character
  | .LineText => (· != 10)

theorem in_run_eq (byte : U8) (run : encoding.Run) :
    encoding.in_run byte run ⦃ b => b = runP run byte.val ⦄ := by
  unfold encoding.in_run
  cases run
  · simp only [u8_eq_iff, cursor.FORM_FEED]
    generalize byte.val = x
    split_ifs <;> (simp only [WP.spec_ok]; apply Bool.eq_iff_iff.2; simp_all [runP, whitespace, oneOf, is])
  · simp only [u8_eq_iff]
    generalize byte.val = x
    split_ifs <;> (simp only [WP.spec_ok]; apply Bool.eq_iff_iff.2; simp_all [runP, oneOf, is])
  · step with name.is_name_start_eq as ⟨b, hb⟩
    simp only [u8_eq_iff]
    split
    · simp only [WP.spec_ok]
      apply Bool.eq_iff_iff.2
      simp only [runP, encoding_name_character, ascii_name_character, Bool.or_eq_true]
      subst hb
      simp only [Bool.or_eq_true] at *
      tauto
    · step with number.is_digit_eq as ⟨b1, hb1⟩
      generalize hx : byte.val = x at hb hb1
      split_ifs
      all_goals simp only [WP.spec_ok]
      all_goals apply Bool.eq_iff_iff.2
      all_goals simp_all [runP, encoding_name_character, ascii_name_character,
          Proofs.Lexical.Model.dec_digit, oneOf, is]
  · simp only [WP.spec_ok, runP]
    apply Bool.eq_iff_iff.2
    simp [u8_eq_iff]

theorem scan_run_loop_eq (source : Slice U8) (run : encoding.Run) (pos : Usize)
    (h : pos.val ≤ source.length) :
    encoding.scan_run_loop source run pos ⦃ r =>
      r.val = pos.val + (((specSrc source).drop pos.val).takeWhile (runP run)).length ⦄ := by
  unfold encoding.scan_run_loop
  dsimp only
  split
  next hlt =>
    have hd := drop_cons_getD (specSrc source) pos.val (by rw [specSrc_length]; scalar_tac)
    step with index_getD as ⟨b, hb⟩
    step with in_run_eq as ⟨g, hg⟩
    split
    next hgt =>
      step as ⟨pos1, hpos1⟩
      apply WP.spec_mono (scan_run_loop_eq source run pos1 (by scalar_tac))
      intro r hr
      rw [hr, hd, ← hb, List.takeWhile_cons, ← hg]
      simp only [hgt, ↓reduceIte, List.length_cons, hpos1]
      scalar_tac
    next hgf =>
      simp only [WP.spec_ok]
      rw [hd, ← hb, List.takeWhile_cons, ← hg]
      simp [hgf]
  next hge =>
    simp only [WP.spec_ok]
    rw [name.specSrc_drop_end source pos.val (by scalar_tac)]
    simp
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem scan_run_eq (source : Slice U8) (start : Usize) (run : encoding.Run)
    (h : start.val ≤ source.length) :
    encoding.scan_run source start run ⦃ r =>
      r.val = start.val + (((specSrc source).drop start.val).takeWhile (runP run)).length ⦄ :=
  scan_run_loop_eq source run start h

def codingAt (s : List Nat) (p : Nat) : Bool :=
  99 == s.getD p 0 && 111 == s.getD (p + 1) 0 && 100 == s.getD (p + 2) 0 &&
    105 == s.getD (p + 3) 0 && 110 == s.getD (p + 4) 0 && 103 == s.getD (p + 5) 0 &&
    (s.getD (p + 6) 0 == 58 || s.getD (p + 6) 0 == 61)

theorem coding_head (s : List Nat) (p : Nat) :
    (starts "coding" (s.drop p) && ((s.drop p).drop 6).head?.any (oneOf ":=")) = codingAt s p := by
  have ha : ascii "coding" = [99, 111, 100, 105, 110, 103] := by decide
  have e0 : s.getD p 0 = (s.drop p).getD 0 0 := by rw [drop_getD, Nat.add_zero]
  unfold codingAt
  simp only [e0, ← drop_getD]
  generalize s.drop p = u
  rcases u with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [starts, ha, oneOf, is, List.isPrefixOf_cons_cons, Bool.and_assoc]

theorem at_coding_eq (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
    encoding.at_coding source pos ⦃ b => b = codingAt (specSrc source) pos.val ⦄ := by
  unfold encoding.at_coding
  step as ⟨i1, hi1⟩
  split
  next hshort =>
    simp only [WP.spec_ok]
    have h6 : (specSrc source).getD (pos.val + 6) 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by rw [specSrc_length]; scalar_tac)]
      rfl
    simp only [List.getD_eq_getElem?_getD] at h6
    simp [codingAt, h6]
  next hlong =>
    step as ⟨i2, hi2⟩
    step with index_getD as ⟨mark, hmark⟩
    step with index_getD as ⟨i3, hi3⟩
    simp only [u8_eq_iff]
    repeat' (first | (step with index_getD as ⟨x, hx⟩) | (step as ⟨j, hj⟩) | split)
    all_goals simp only [WP.spec_ok]
    all_goals (apply Bool.eq_iff_iff.2; simp_all [codingAt])

end Proofs.Lexical.Lines
