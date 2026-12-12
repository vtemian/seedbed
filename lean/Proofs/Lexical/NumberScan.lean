import Aeneas
import SeedbedPython.Funs
import Proofs.Number
import Proofs.Lexical.Bridge
import Proofs.Lexical.Decode
import Proofs.Lexical.Names
import Proofs.Lexical.NumberModel
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Model

open Spec Spec.Lexical

theorem run_cons_pos (p : Nat → Bool) (c : Nat) (w : List Nat) (h : p c = true) :
    run p (c :: w) = run p w + 1 := by
  cases w <;> simp [run, h]

theorem run_zero (p : Nat → Bool) (c : Nat) (w : List Nat) (h : p c = false)
    (h2 : (is '_' c && p (w.getD 0 0)) = false) : run p (c :: w) = 0 := by
  cases w with
  | nil => simp [run, h]
  | cons d w =>
    simp only [List.getD_cons_zero] at h2
    simp [run, h, h2]

theorem run_underscore (p : Nat → Bool) (d : Nat) (w : List Nat) (h0 : p 95 = false) (hd : p d = true) :
    run p (95 :: d :: w) = run p (d :: w) + 1 := by
  have h95 : is '_' 95 = true := rfl
  rw [run_cons_pos p d w hd]
  simp only [run, h0, h95, hd, Bool.and_self, ↓reduceIte, Bool.false_eq_true]

theorem run_takeWhile (p : Nat → Bool) (w : List Nat) :
    run p w = (w.takeWhile p).length + run p (w.drop (w.takeWhile p).length) := by
  induction w with
  | nil => simp [run]
  | cons c w ih =>
    by_cases h : p c = true
    · rw [run_cons_pos p c w h, List.takeWhile_cons_of_pos h, List.length_cons, ih,
        List.drop_succ_cons]
      scalar_tac
    · rw [List.takeWhile_cons_of_neg h]
      simp

theorem getD_drop_takeWhile (p : Nat → Bool) (h0 : p 0 = false) (l : List Nat) :
    p ((l.drop (l.takeWhile p).length).getD 0 0) = false := by
  induction l with
  | nil => simpa using h0
  | cons c l ih =>
    by_cases h : p c = true
    · rw [List.takeWhile_cons_of_pos h, List.length_cons, List.drop_succ_cons]
      exact ih
    · rw [List.takeWhile_cons_of_neg h]
      simpa using h

theorem to_spec_shift (i k : Nat) (m : Except Nat Nat) : to_spec i (shift k m) = to_spec (i + k) m := by
  cases m <;> simp [to_spec, shift, Nat.add_assoc]

theorem groups_to_spec (p : Nat → Bool) (s : List Nat) (pos e : Nat) (next : List Nat → Except Nat Nat)
    (he : e = pos + run p (s.drop pos)) :
    to_spec pos (groups p (s.drop pos) next) =
      if is '_' (s.getD e 0) then .error (.UnexpectedByte e) else to_spec e (next (s.drop e)) := by
  unfold groups
  rw [drop_getD, List.drop_drop, ← he]
  split
  · simp only [to_spec, he]
  · rw [to_spec_shift, ← he]

end Proofs.Lexical.Model

namespace seedbed_python.lexer.number

open parser Proofs.Lexical.Model

def radix_pred : Radix → Nat → Bool
  | .Binary => bin_digit
  | .Octal => oct_digit
  | .Decimal => dec_digit
  | .Hex => hex_digit

theorem radix_pred_zero (radix : Radix) : radix_pred radix 0 = false := by
  cases radix <;> rfl

theorem radix_pred_underscore (radix : Radix) : radix_pred radix 95 = false := by
  cases radix <;> rfl

theorem is_digit_eq (byte : U8) : cursor.is_digit byte ⦃ b => b = dec_digit byte.val ⦄ := by
  unfold cursor.is_digit
  repeat' split
  all_goals simp only [WP.spec_ok]
  all_goals simp only [dec_digit, Spec.Lexical.between, Char.toNat, Char.ofNat, Nat.isValidChar]
  all_goals simp
  all_goals scalar_tac

theorem is_hex_digit_eq (byte : U8) : is_hex_digit byte ⦃ b => b = hex_digit byte.val ⦄ := by
  unfold is_hex_digit
  repeat' split
  all_goals simp only [WP.spec_ok]
  all_goals simp only [hex_digit, Spec.Lexical.between]
  all_goals simp
  all_goals scalar_tac

theorem in_radix_eq (radix : Radix) (byte : U8) :
    in_radix radix byte ⦃ b => b = radix_pred radix byte.val ⦄ := by
  unfold in_radix
  cases radix
  · repeat' split
    all_goals simp only [WP.spec_ok, radix_pred, bin_digit, Spec.Lexical.between]
    all_goals simp
    all_goals scalar_tac
  · repeat' split
    all_goals simp only [WP.spec_ok, radix_pred, oct_digit, Spec.Lexical.between]
    all_goals simp
    all_goals scalar_tac
  · exact is_digit_eq byte
  · exact is_hex_digit_eq byte

theorem getD_of_lt (source : Slice U8) (pos : Nat) (h : pos < source.length) :
    (specSrc source).getD pos 0 = (source.val[pos]'(by scalar_tac)).val := by
  have hd := name.specSrc_drop source pos h
  have := congrArg (fun l => l.getD 0 0) hd
  simp only [Spec.Lexical.drop_getD, Nat.add_zero, List.getD_cons_zero] at this
  exact this

theorem scan_radix_loop_eq (source : Slice U8) (radix : Radix) (pos : Usize)
    (h : pos.val ≤ source.length) :
    scan_radix_loop source radix pos ⦃ r => r.val = pos.val +
      (((specSrc source).drop pos.val).takeWhile (radix_pred radix)).length ⦄ := by
  unfold scan_radix_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨byte, hbyte⟩
    have hd := name.specSrc_drop source pos.val hlt
    rw [← hbyte] at hd
    step with in_radix_eq radix byte as ⟨b, hb⟩
    rw [hd]
    split
    · rename_i hbt
      rw [List.takeWhile_cons_of_pos (by rw [← hb]; exact hbt)]
      step as ⟨pos1, hpos1⟩
      apply WP.spec_mono (scan_radix_loop_eq source radix pos1 (by scalar_tac))
      intro r hr
      have e : pos1.val = pos.val + 1 := by scalar_tac
      rw [hr, e, List.length_cons]
      scalar_tac
    · rename_i hbt
      rw [List.takeWhile_cons_of_neg (by rw [← hb]; exact hbt)]
      simp
  · simp only [WP.spec_ok]
    rw [name.specSrc_drop_end source pos.val (by scalar_tac)]
    simp
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem scan_radix_eq (source : Slice U8) (start : Usize) (radix : Radix)
    (h : start.val ≤ source.length) :
    scan_radix source start radix ⦃ r => r.val = start.val +
      (((specSrc source).drop start.val).takeWhile (radix_pred radix)).length ⦄ :=
  scan_radix_loop_eq source radix start h

def groups_result (s : List Nat) (e : Usize) : core.result.Result Usize error.LexError :=
  if Spec.Lexical.is '_' (s.getD e.val 0) then .Err (.UnexpectedByte e) else .Ok e

theorem takeWhile_end (source : Slice U8) (pos : Nat) (p : Nat → Bool) :
    pos + (((specSrc source).drop pos).takeWhile p).length ≤ source.length ∨ source.length < pos := by
  have h1 := (List.takeWhile_prefix p (l := (specSrc source).drop pos)).length_le
  simp only [List.length_drop, specSrc, List.length_map] at h1 ⊢
  scalar_tac

theorem scan_groups_loop_eq (source : Slice U8) (radix : Radix) (pos : Usize)
    (h : pos.val ≤ source.length)
    (hn : radix_pred radix ((specSrc source).getD pos.val 0) = false) :
    scan_groups_loop source radix pos ⦃ r => ∃ e : Usize,
      e.val = pos.val + run (radix_pred radix) ((specSrc source).drop pos.val) ∧
      e.val ≤ source.length ∧ r = groups_result (specSrc source) e ⦄ := by
  unfold scan_groups_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨byte, hbyte⟩
    have hd := name.specSrc_drop source pos.val hlt
    have hg := getD_of_lt source pos.val hlt
    rw [← hbyte] at hd hg
    split
    · rename_i h95
      have hb95 : byte.val = 95 := by rw [h95]; rfl
      step as ⟨i2, hi2⟩
      step with name.byte_at_getD source i2 as ⟨i3, hi3⟩
      step with in_radix_eq radix i3 as ⟨b, hb⟩
      split
      · rename_i hbt
        have hi2lt : i2.val < source.length := by
          rcases Nat.lt_or_ge i2.val source.length with g | g
          · exact g
          · exfalso
            rw [List.getD_eq_default _ _ (by simp only [specSrc, List.length_map]; scalar_tac)] at hi3
            rw [hi3, radix_pred_zero] at hb
            rw [hb] at hbt
            exact Bool.false_ne_true hbt
        step with scan_radix_eq source i2 radix (by scalar_tac) as ⟨pos1, hpos1⟩
        have hd2 := name.specSrc_drop source i2.val hi2lt
        have hg2 := getD_of_lt source i2.val hi2lt
        have hpd : radix_pred radix (source.val[i2.val]'(by scalar_tac)).val = true := by
          rw [← hg2, ← hi3, ← hb]
          exact hbt
        have hend := takeWhile_end source i2.val (radix_pred radix)
        have hn1 : radix_pred radix ((specSrc source).getD pos1.val 0) = false := by
          have := getD_drop_takeWhile (radix_pred radix) (radix_pred_zero radix)
            ((specSrc source).drop i2.val)
          rw [List.drop_drop, Spec.Lexical.drop_getD, Nat.add_zero] at this
          rw [hpos1]
          exact this
        apply WP.spec_mono (scan_groups_loop_eq source radix pos1 (by scalar_tac) hn1)
        intro r ⟨e, he, hle, hr⟩
        refine ⟨e, ?_, hle, hr⟩
        have hrun := run_takeWhile (radix_pred radix) ((specSrc source).drop i2.val)
        rw [List.drop_drop, ← hpos1] at hrun
        rw [hd, hb95, ← hi2, hd2, run_underscore _ _ _ (radix_pred_underscore radix) hpd, ← hd2, hrun, he,
          hpos1]
        scalar_tac
      · rename_i hbt
        step*
        have hc : (Spec.Lexical.is '_' 95 &&
            radix_pred radix ((List.drop (pos.val + 1) (specSrc source)).getD 0 0)) = false := by
          rw [Spec.Lexical.drop_getD, Nat.add_zero, ← hi2, ← hi3, ← hb,
            show b = false by simpa using hbt, Bool.and_false]
        refine ⟨pos, ?_, by scalar_tac, ?_⟩
        · rw [hd, hb95, run_zero _ _ _ (radix_pred_underscore radix) hc]
          rfl
        · rw [groups_result, hg, hb95, le_post]
          simp [Spec.Lexical.is]
    · rename_i h95
      have hb95 : byte.val ≠ 95 := fun e => h95 (UScalar.eq_of_val_eq e)
      simp only [WP.spec_ok]
      refine ⟨pos, ?_, by scalar_tac, ?_⟩
      · rw [hd, run_zero _ _ _ (by rw [← hg]; exact hn)]
        · rfl
        · simp [Spec.Lexical.is, hb95]
      · rw [groups_result, hg]
        simp [Spec.Lexical.is, hb95]
  · simp only [WP.spec_ok]
    refine ⟨pos, ?_, by scalar_tac, ?_⟩
    · rw [name.specSrc_drop_end source pos.val (by scalar_tac)]
      rfl
    · rw [groups_result, List.getD_eq_default _ _ (by simp only [specSrc, List.length_map]; scalar_tac)]
      rfl
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem scan_groups_eq (source : Slice U8) (pos : Usize) (radix : Radix)
    (h : pos.val ≤ source.length) :
    scan_groups source pos radix ⦃ r => ∃ e : Usize,
      e.val = pos.val + run (radix_pred radix) ((specSrc source).drop pos.val) ∧
      e.val ≤ source.length ∧ r = groups_result (specSrc source) e ⦄ := by
  unfold scan_groups
  step with scan_radix_eq source pos radix h as ⟨pos1, hpos1⟩
  have hend := takeWhile_end source pos.val (radix_pred radix)
  have hn1 : radix_pred radix ((specSrc source).getD pos1.val 0) = false := by
    have := getD_drop_takeWhile (radix_pred radix) (radix_pred_zero radix)
      ((specSrc source).drop pos.val)
    rw [List.drop_drop, Spec.Lexical.drop_getD, Nat.add_zero] at this
    rw [hpos1]
    exact this
  apply WP.spec_mono (scan_groups_loop_eq source radix pos1 (by scalar_tac) hn1)
  intro r ⟨e, he, hle, hr⟩
  refine ⟨e, ?_, hle, hr⟩
  rw [run_takeWhile (radix_pred radix) ((specSrc source).drop pos.val), List.drop_drop, he, hpos1]
  scalar_tac

def skipped (s : List Nat) (pos lower upper : Nat) : Nat :=
  if s.getD pos 0 = lower ∨ s.getD pos 0 = upper then pos + 1 else pos

theorem skip_byte_eq (source : Slice U8) (pos : Usize) (lower upper : U8)
    (hl : lower.val ≠ 0) (hu : upper.val ≠ 0) (h : pos.val ≤ source.length) :
    skip_byte source pos lower upper ⦃ r =>
      r.val = skipped (specSrc source) pos.val lower.val upper.val ∧ r.val ≤ source.length ⦄ := by
  unfold skip_byte
  dsimp only
  split
  · rename_i hlt
    step as ⟨b, hbv⟩
    have hg := getD_of_lt source pos.val hlt
    rw [← hbv] at hg
    split
    · rename_i he
      have hc : (specSrc source).getD pos.val 0 = lower.val ∨
          (specSrc source).getD pos.val 0 = upper.val := Or.inl (by rw [hg, he])
      step as ⟨r, hr⟩
      simp only [skipped, hc, ↓reduceIte]
      scalar_tac
    · rename_i he
      split
      · rename_i he2
        have hc : (specSrc source).getD pos.val 0 = lower.val ∨
            (specSrc source).getD pos.val 0 = upper.val := Or.inr (by rw [hg, he2])
        step as ⟨r, hr⟩
        simp only [skipped, hc, ↓reduceIte]
        scalar_tac
      · rename_i he2
        have hc : ¬ ((specSrc source).getD pos.val 0 = lower.val ∨
            (specSrc source).getD pos.val 0 = upper.val) := by
          rw [hg]
          rintro (e | e)
          · exact he (UScalar.eq_of_val_eq e)
          · exact he2 (UScalar.eq_of_val_eq e)
        simp only [WP.spec_ok, skipped, hc, ↓reduceIte]
        scalar_tac
  · rename_i hge
    have h0 : (specSrc source).getD pos.val 0 = 0 :=
      List.getD_eq_default _ _ (by simp only [specSrc, List.length_map]; scalar_tac)
    have hc : ¬ (0 = lower.val ∨ 0 = upper.val) := by
      rintro (e | e)
      · exact hl e.symm
      · exact hu e.symm
    simp only [WP.spec_ok, skipped, h0, hc, ↓reduceIte]
    scalar_tac

theorem starts_with_loop_eq (source word : Slice U8) (pos index : Usize)
    (h : pos.val + word.length ≤ source.length) (hi : index.val ≤ word.length) :
    starts_with_loop source pos word index ⦃ b =>
      b = ((specSrc word).drop index.val).isPrefixOf ((specSrc source).drop (pos.val + index.val)) ⦄ := by
  unfold starts_with_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨i1, hi1⟩
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    rw [name.specSrc_drop word index.val hlt, ← hi1, name.specSrc_drop source i1.val (by scalar_tac),
      ← hb1, ← hb2, List.isPrefixOf_cons_cons]
    split
    · rename_i hne
      have hv : (b2.val == b1.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        rw [bne_iff_ne] at hne
        exact hne (UScalar.eq_of_val_eq e).symm
      simp only [WP.spec_ok, hv, Bool.false_and]
    · rename_i heq
      have hv : (b2.val == b1.val) = true := by
        rw [beq_iff_eq]
        exact (by simpa using heq : b1.val = b2.val).symm
      step as ⟨index1, hindex1⟩
      apply WP.spec_mono (starts_with_loop_eq source word pos index1 h (by scalar_tac))
      intro r hr
      rw [hr, hv, Bool.true_and, hindex1, hi1]
      simp only [Nat.add_assoc]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by simp only [specSrc, List.length_map]; scalar_tac)]
    rfl
termination_by word.length - index.val
decreasing_by scalar_decr_tac

theorem starts_with_eq (source word : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
    starts_with source pos word ⦃ b =>
      b = (specSrc word).isPrefixOf ((specSrc source).drop pos.val) ⦄ := by
  unfold starts_with
  dsimp only
  split
  · exact absurd h (by scalar_tac)
  · step as ⟨i2, hi2⟩
    split
    · simp only [WP.spec_ok]
      symm
      rw [Bool.eq_false_iff]
      intro hp
      have := (List.isPrefixOf_iff_prefix.1 hp).length_le
      simp only [specSrc, List.length_map, List.length_drop] at this
      scalar_tac
    · apply WP.spec_mono (starts_with_loop_eq source word pos 0#usize (by scalar_tac) (by simp))
      intro b hb
      simpa using hb

theorem any_pic (v : List Nat) (k : Nat) :
    (v[k]?.any Spec.Lexical.potential_identifier_character) =
      Spec.Lexical.potential_identifier_character (v.getD k 0) := by
  cases hv : v[k]? <;> simp [List.getD_eq_getElem?_getD, hv, Spec.Lexical.potential_identifier_character,
    Spec.Lexical.ascii_name_character, Spec.Lexical.between, Spec.Lexical.is]

theorem ascii_name_eq (x : Nat) : Spec.Lexical.ascii_name_character x =
    (Spec.Lexical.between 'a' 'z' x || Spec.Lexical.between 'A' 'Z' x || Spec.Lexical.is '_' x ||
      Spec.Lexical.between '0' '9' x) := by
  unfold Spec.Lexical.ascii_name_character
  generalize Spec.Lexical.between 'a' 'z' x = a
  generalize Spec.Lexical.between 'A' 'Z' x = b
  generalize Spec.Lexical.between '0' '9' x = c
  generalize Spec.Lexical.is '_' x = d
  revert a b c d
  decide

def word_test (l v : List Nat) : Bool :=
  l.isPrefixOf v && !(v[l.length]?.any Spec.Lexical.potential_identifier_character)

theorem word_at_eq (source word : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
    word_at source pos word ⦃ b => b = word_test (specSrc word) ((specSrc source).drop pos.val) ⦄ := by
  unfold word_at
  step with starts_with_eq source word pos h as ⟨b, hb⟩
  unfold word_test
  rw [← hb]
  split
  · rename_i hbt
    rw [hbt, Bool.true_and, any_pic, Spec.Lexical.drop_getD]
    have hwl : (specSrc word).length = word.length := by simp [specSrc]
    rw [hwl]
    have hle : pos.val + word.length ≤ source.length := by
      have hp := (List.isPrefixOf_iff_prefix.1 (by rw [← hb]; exact hbt)).length_le
      simp only [specSrc, List.length_map, List.length_drop] at hp
      scalar_tac
    step as ⟨i1, hi1⟩
    step with name.byte_at_getD source i1 as ⟨next, hnext⟩
    have hidx : i1.val = pos.val + word.length := by scalar_tac
    rw [← hidx, ← hnext]
    split
    · rename_i hlt
      have h128 : ¬ 128 ≤ next.val := by
        clear * - hlt
        scalar_tac
      step with name.is_name_continue_eq next as ⟨b1, hb1⟩
      simp only [Spec.Lexical.potential_identifier_character, ascii_name_eq, ← hb1, h128,
        decide_false, Bool.or_false]
      cases b1 <;> rfl
    · rename_i hge
      have h128 : 128 ≤ next.val := by
        clear * - hge
        scalar_tac
      simp [Spec.Lexical.potential_identifier_character, h128]
  · rename_i hbf
    simp only [WP.spec_ok]
    rw [show b = false by simpa using hbf, Bool.false_and]

theorem keyword_after_number_eq (v : List Nat) : Spec.Lexical.keyword_after_number v =
    (word_test ([97#u8, 110#u8, 100#u8].map (fun b : U8 => b.val)) v ||
      (word_test ([101#u8, 108#u8, 115#u8, 101#u8].map (fun b : U8 => b.val)) v ||
      (word_test ([102#u8, 111#u8, 114#u8].map (fun b : U8 => b.val)) v ||
      (word_test ([110#u8, 111#u8, 116#u8].map (fun b : U8 => b.val)) v ||
      (word_test ([111#u8, 114#u8].map (fun b : U8 => b.val)) v ||
      (([105#u8, 102#u8].map (fun b : U8 => b.val)).isPrefixOf v ||
      (([105#u8, 110#u8].map (fun b : U8 => b.val)).isPrefixOf v ||
      ([105#u8, 115#u8].map (fun b : U8 => b.val)).isPrefixOf v))))))) := by
  unfold Spec.Lexical.keyword_after_number word_test
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
  rfl

theorem specSrc_lit (n : Usize) (l : List U8) (hl : l.length = n.val) :
    specSrc (Array.make n l hl).to_slice = l.map (fun b => b.val) := by
  simp [specSrc, Array.to_slice]

theorem keyword_follows_eq (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
    keyword_follows source pos ⦃ b =>
      b = Spec.Lexical.keyword_after_number ((specSrc source).drop pos.val) ⦄ := by
  unfold keyword_follows
  rw [keyword_after_number_eq]
  step as ⟨s0, hs0⟩
  step with word_at_eq source s0 pos h as ⟨b0, hb0⟩
  rw [hs0, specSrc_lit] at hb0
  rw [← hb0]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or]
  rename_i hbt
  rw [show b0 = false by simpa using hbt, Bool.false_or]
  step as ⟨s1, hs1⟩
  step with word_at_eq source s1 pos h as ⟨b1, hb1⟩
  rw [hs1, specSrc_lit] at hb1
  rw [← hb1]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or]
  rename_i hbt
  rw [show b1 = false by simpa using hbt, Bool.false_or]
  step as ⟨s2, hs2⟩
  step with word_at_eq source s2 pos h as ⟨b2, hb2⟩
  rw [hs2, specSrc_lit] at hb2
  rw [← hb2]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or]
  rename_i hbt
  rw [show b2 = false by simpa using hbt, Bool.false_or]
  step as ⟨s3, hs3⟩
  step with word_at_eq source s3 pos h as ⟨b3, hb3⟩
  rw [hs3, specSrc_lit] at hb3
  rw [← hb3]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or]
  rename_i hbt
  rw [show b3 = false by simpa using hbt, Bool.false_or]
  step as ⟨s4, hs4⟩
  step with word_at_eq source s4 pos h as ⟨b4, hb4⟩
  rw [hs4, specSrc_lit] at hb4
  rw [← hb4]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or]
  rename_i hbt
  rw [show b4 = false by simpa using hbt, Bool.false_or]
  step as ⟨s5, hs5⟩
  step with starts_with_eq source s5 pos h as ⟨b5, hb5⟩
  rw [hs5, specSrc_lit] at hb5
  rw [← hb5]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or]
  rename_i hbt
  rw [show b5 = false by simpa using hbt, Bool.false_or]
  step as ⟨s6, hs6⟩
  step with starts_with_eq source s6 pos h as ⟨b6, hb6⟩
  rw [hs6, specSrc_lit] at hb6
  rw [← hb6]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or]
  rename_i hbt
  rw [show b6 = false by simpa using hbt, Bool.false_or]
  step as ⟨s7, hs7⟩
  apply WP.spec_mono (starts_with_eq source s7 pos h)
  intro b hb
  rw [hb, hs7, specSrc_lit]

theorem end_of_number_eq (source : Slice U8) (e : Usize) (h : e.val ≤ source.length) :
    end_of_number source e ⦃ r => specEnd r = to_spec e.val (end_m ((specSrc source).drop e.val)) ⦄ := by
  unfold end_of_number end_m
  step with keyword_follows_eq source e h as ⟨b, hb⟩
  rw [← hb]
  split
  · rename_i hbt
    simp only [WP.spec_ok, hbt, Bool.true_or, ↓reduceIte, specEnd]
    rfl
  · rename_i hbt
    rw [show b = false by simpa using hbt, Bool.false_or]
    step with name.byte_at_getD source e as ⟨i, hi⟩
    step with name.is_name_continue_eq i as ⟨b1, hb1⟩
    rw [Spec.Lexical.drop_getD, Nat.add_zero, ← hi, ascii_name_eq, ← hb1]
    split
    · rename_i hb1t
      step as ⟨le, hle⟩
      simp only [hb1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, specEnd, hle]
      rfl
    · rename_i hb1t
      simp only [WP.spec_ok, show b1 = false by simpa using hb1t, Bool.not_false, ↓reduceIte, specEnd]
      rfl

theorem is_of_ne (b c : U8) (ch : Char) (hc : c.val = ch.toNat) (h : ¬ b = c) :
    Spec.Lexical.is ch b.val = false := by
  unfold Spec.Lexical.is
  rw [← hc, beq_eq_false_iff_ne]
  exact fun e => h (UScalar.eq_of_val_eq e)

def skip_len (s : List Nat) (pos : Nat) (a b : Char) : Nat :=
  if (Spec.Lexical.is a (s.getD pos 0) || Spec.Lexical.is b (s.getD pos 0)) = true then 1 else 0

theorem skip_chars (source : Slice U8) (pos : Usize) (a b : Char) (lower upper : U8)
    (ha : lower.val = a.toNat) (hb : upper.val = b.toNat) (ha0 : lower.val ≠ 0) (hb0 : upper.val ≠ 0)
    (h : pos.val ≤ source.length) :
    skip_byte source pos lower upper ⦃ r =>
      r.val = pos.val + skip_len (specSrc source) pos.val a b ∧ r.val ≤ source.length ⦄ := by
  apply WP.spec_mono (skip_byte_eq source pos lower upper ha0 hb0 h)
  intro r ⟨hr, hle⟩
  refine ⟨?_, hle⟩
  rw [hr]
  unfold skipped skip_len
  have hiff : (Spec.Lexical.is a ((specSrc source).getD pos.val 0) ||
      Spec.Lexical.is b ((specSrc source).getD pos.val 0)) = true ↔
      ((specSrc source).getD pos.val 0 = lower.val ∨ (specSrc source).getD pos.val 0 = upper.val) := by
    simp [Spec.Lexical.is, ha, hb]
  by_cases hc : ((specSrc source).getD pos.val 0 = lower.val ∨ (specSrc source).getD pos.val 0 = upper.val)
  · simp only [hc, hiff, ↓reduceIte]
  · simp only [hc, hiff, ↓reduceIte, Nat.add_zero]

theorem break_err (x : error.LexError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
      (core.convert.FromSame error.LexError) (.Err x) ⦃ r => specEnd r = .error (specErr x) ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specEnd]

theorem groups_bind (source : Slice U8) (pos : Usize) (radix : Radix) (h : pos.val ≤ source.length)
    (F : core.ops.control_flow.ControlFlow (core.result.Result Never error.LexError) Usize →
      Result (core.result.Result Usize error.LexError))
    (M : Except Spec.Lexical.LexError Nat)
    (hc : ∀ e : Usize, e.val = pos.val + run (radix_pred radix) ((specSrc source).drop pos.val) →
      e.val ≤ source.length → Spec.Lexical.is '_' ((specSrc source).getD e.val 0) = false →
      F (.Continue e) ⦃ r => specEnd r = M ⦄)
    (hb : ∀ e : Usize, e.val = pos.val + run (radix_pred radix) ((specSrc source).drop pos.val) →
      Spec.Lexical.is '_' ((specSrc source).getD e.val 0) = true →
      F (.Break (.Err (.UnexpectedByte e))) ⦃ r => specEnd r = M ⦄) :
    (do
      let r ← scan_groups source pos radix
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      F cf) ⦃ r => specEnd r = M ⦄ := by
  step with scan_groups_eq source pos radix h as ⟨r, e, he, hle, hr⟩
  subst hr
  unfold groups_result
  cases hu : Spec.Lexical.is '_' ((specSrc source).getD e.val 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    exact hc e he hle hu
  · simp only [↓reduceIte]
    step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
    subst hcf
    exact hb e he hu

theorem groups_bind_m (source : Slice U8) (pos : Usize) (radix : Radix) (h : pos.val ≤ source.length)
    (F : core.ops.control_flow.ControlFlow (core.result.Result Never error.LexError) Usize →
      Result (core.result.Result Usize error.LexError))
    (m : List Nat → Except Nat Nat)
    (hc : ∀ e : Usize, e.val ≤ source.length →
      F (.Continue e) ⦃ r => specEnd r = to_spec e.val (m ((specSrc source).drop e.val)) ⦄)
    (hb : ∀ x : error.LexError, F (.Break (.Err x)) ⦃ r => specEnd r = .error (specErr x) ⦄) :
    (do
      let r ← scan_groups source pos radix
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      F cf) ⦃ r => specEnd r =
        to_spec pos.val (groups (radix_pred radix) ((specSrc source).drop pos.val) m) ⦄ := by
  apply groups_bind source pos radix h F
  · intro e he hle hu
    rw [groups_to_spec (radix_pred radix) (specSrc source) pos.val e.val m he, hu]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hc e hle
  · intro e he hu
    rw [groups_to_spec (radix_pred radix) (specSrc source) pos.val e.val m he, hu]
    simp only [↓reduceIte]
    apply WP.spec_mono (hb _)
    intro r hr
    rw [hr]
    rfl

theorem lex_imaginary_eq (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    lex_imaginary source start ⦃ r =>
      specEnd r = to_spec start.val (imaginary_m ((specSrc source).drop start.val)) ⦄ := by
  unfold lex_imaginary
  step with skip_chars source start 'j' 'J' 106#u8 74#u8 rfl rfl (by decide) (by decide) h as
    ⟨i, hi, hile⟩
  apply WP.spec_mono (end_of_number_eq source i hile)
  intro r hr
  rw [hr]
  unfold skip_len at hi
  unfold imaginary_m
  rw [Spec.Lexical.drop_getD, Nat.add_zero]
  split
  · rename_i hc
    simp only [hc, ↓reduceIte] at hi
    rw [to_spec_shift, List.drop_drop, hi]
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
    rw [hi]

theorem lex_exponent_eq (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    lex_exponent source start ⦃ r =>
      specEnd r = to_spec start.val (exponent_m ((specSrc source).drop start.val)) ⦄ := by
  unfold lex_exponent
  step with skip_chars source start 'e' 'E' 101#u8 69#u8 rfl rfl (by decide) (by decide) h as
    ⟨after, ha, hale⟩
  unfold skip_len at ha
  by_cases he : (Spec.Lexical.is 'e' ((specSrc source).getD start.val 0) ||
      Spec.Lexical.is 'E' ((specSrc source).getD start.val 0)) = true
  · simp only [he, ↓reduceIte] at ha
    split
    · rename_i hae
      rw [hae] at ha
      exact absurd ha.symm (Nat.succ_ne_self _)
    step with skip_chars source after '+' '-' 43#u8 45#u8 rfl rfl (by decide) (by decide) hale as
      ⟨digits, hd, hdle⟩
    unfold skip_len at hd
    rw [ha] at hd
    step with name.byte_at_getD source digits as ⟨i, hi⟩
    step with is_digit_eq i as ⟨b, hb⟩
    by_cases hs : (Spec.Lexical.is '+' ((specSrc source).getD (start.val + 1) 0) ||
        Spec.Lexical.is '-' ((specSrc source).getD (start.val + 1) 0)) = true
    · simp only [hs, ↓reduceIte] at hd
      have hd2 : digits.val = start.val + 2 := hd
      rw [hd2] at hi
      split
      · rename_i hbt
        have hdg : dec_digit ((specSrc source).getD (start.val + 2) 0) = true := by
          rw [← hi, ← hb, hbt]
        have hm : exponent_m ((specSrc source).drop start.val) =
            shift 2 (groups dec_digit ((specSrc source).drop (start.val + 2)) imaginary_m) := by
          unfold exponent_m
          simp only [Spec.Lexical.drop_getD, Nat.add_zero, List.drop_drop, he, hs, hdg, ↓reduceIte]
        rw [hm, to_spec_shift, ← hd2]
        apply groups_bind_m source digits .Decimal hdle
        · intro e hle
          exact lex_imaginary_eq source e hle
        · intro x
          exact break_err x
      · rename_i hbf
        have hdg : dec_digit ((specSrc source).getD (start.val + 2) 0) = false := by
          rw [← hi, ← hb]
          simpa using hbf
        have hm : exponent_m ((specSrc source).drop start.val) = .error 2 := by
          unfold exponent_m
          simp only [Spec.Lexical.drop_getD, Nat.add_zero, he, hs, hdg, Bool.false_eq_true, ↓reduceIte]
        rw [hm]
        split
        · step as ⟨le, hle⟩
          simp only [specEnd, hle, specErr, to_spec, hd2]
        · rename_i hng
          have : digits > after := by
            clear * - hd2 ha
            scalar_tac
          exact absurd this hng
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hd
      rw [hd] at hi
      split
      · rename_i hbt
        have hdg : dec_digit ((specSrc source).getD (start.val + 1) 0) = true := by
          rw [← hi, ← hb, hbt]
        have hm : exponent_m ((specSrc source).drop start.val) =
            shift 1 (groups dec_digit ((specSrc source).drop (start.val + 1)) imaginary_m) := by
          unfold exponent_m
          simp only [Spec.Lexical.drop_getD, Nat.add_zero, List.drop_drop, he, hs, hdg,
            Bool.false_eq_true, ↓reduceIte]
        rw [hm, to_spec_shift, ← hd]
        apply groups_bind_m source digits .Decimal hdle
        · intro e hle
          exact lex_imaginary_eq source e hle
        · intro x
          exact break_err x
      · rename_i hbf
        have hdg : dec_digit ((specSrc source).getD (start.val + 1) 0) = false := by
          rw [← hi, ← hb]
          simpa using hbf
        have hm : exponent_m ((specSrc source).drop start.val) = end_m ((specSrc source).drop start.val) := by
          unfold exponent_m
          simp only [Spec.Lexical.drop_getD, Nat.add_zero, he, hs, hdg, Bool.false_eq_true, ↓reduceIte]
        rw [hm]
        split
        · rename_i hgt
          exfalso
          clear * - hd ha hgt
          scalar_tac
        · exact end_of_number_eq source start h
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ha
    have hae : after = start := UScalar.eq_of_val_eq ha
    have hm : exponent_m ((specSrc source).drop start.val) = imaginary_m ((specSrc source).drop start.val) := by
      unfold exponent_m
      simp only [Spec.Lexical.drop_getD, Nat.add_zero, he, Bool.false_eq_true, ↓reduceIte]
    rw [hm]
    split
    · exact lex_imaginary_eq source start h
    · rename_i hne
      exact absurd hae hne

theorem lex_fraction_eq (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    lex_fraction source start ⦃ r =>
      specEnd r = to_spec start.val (fraction_m ((specSrc source).drop start.val)) ⦄ := by
  unfold lex_fraction
  step with name.byte_at_getD source start as ⟨i, hi⟩
  step with is_digit_eq i as ⟨b, hb⟩
  split
  · rename_i hbt
    have hm : fraction_m ((specSrc source).drop start.val) =
        groups dec_digit ((specSrc source).drop start.val) exponent_m := by
      unfold fraction_m
      simp only [Spec.Lexical.drop_getD, Nat.add_zero, ← hi, ← hb, hbt, ↓reduceIte]
    rw [hm]
    apply groups_bind_m source start .Decimal h
    · intro e hle
      exact lex_exponent_eq source e hle
    · intro x
      exact break_err x
  · rename_i hbf
    have hm : fraction_m ((specSrc source).drop start.val) = exponent_m ((specSrc source).drop start.val) := by
      unfold fraction_m
      simp only [Spec.Lexical.drop_getD, Nat.add_zero, ← hi, ← hb, show b = false by simpa using hbf,
        Bool.false_eq_true, ↓reduceIte]
    rw [hm]
    exact lex_exponent_eq source start h

theorem val_ne (b c : U8) (h : ¬ b = c) : b.val ≠ c.val := fun e => h (UScalar.eq_of_val_eq e)

theorem is_float_tail_eq (byte : U8) : is_float_tail byte ⦃ b => b = float_tail byte.val ⦄ := by
  unfold is_float_tail
  split
  all_goals simp only [WP.spec_ok]
  all_goals first
    | decide
    | (rename_i h1 h2 h3 h4 h5
       have n1 := val_ne _ _ h1
       have n2 := val_ne _ _ h2
       have n3 := val_ne _ _ h3
       have n4 := val_ne _ _ h4
       have n5 := val_ne _ _ h5
       simp only [float_tail, Spec.Lexical.is]
       simp
       exact ⟨fun e => n1 e, fun e => n2 e, fun e => n3 e, fun e => n4 e, fun e => n5 e⟩)

theorem radix_of_none (x : Nat) (h1 : x ≠ 98) (h2 : x ≠ 66) (h3 : x ≠ 111) (h4 : x ≠ 79)
    (h5 : x ≠ 120) (h6 : x ≠ 88) : radix_of x = none := by
  simp [radix_of, Spec.Lexical.is, h1, h2, h3, h4, h5, h6]

theorem prefix_radix_eq (byte : U8) :
    prefix_radix byte ⦃ o => o.map radix_pred = radix_of byte.val ∧ (o ≠ none → byte.val ≠ 0) ⦄ := by
  unfold prefix_radix
  split
  all_goals simp only [WP.spec_ok]
  all_goals first
    | exact ⟨rfl, by decide⟩
    | (rename_i h1 h2 h3 h4 h5 h6
       have n1 := val_ne _ _ h1
       have n2 := val_ne _ _ h2
       have n3 := val_ne _ _ h3
       have n4 := val_ne _ _ h4
       have n5 := val_ne _ _ h5
       have n6 := val_ne _ _ h6
       exact ⟨(radix_of_none _ (fun e => n1 e) (fun e => n2 e) (fun e => n3 e) (fun e => n4 e)
         (fun e => n5 e) (fun e => n6 e)).symm, fun hn => absurd rfl hn⟩)

theorem only_zeros_loop_eq (source : Slice U8) (e pos : Usize) (h : e.val ≤ source.length) :
    only_zeros_loop source e pos ⦃ b =>
      b = (((specSrc source).drop pos.val).take (e.val - pos.val)).all zero_or_underscore ⦄ := by
  unfold only_zeros_loop
  split
  · rename_i hlt
    step as ⟨i, hi⟩
    have hd := name.specSrc_drop source pos.val (by scalar_tac)
    rw [← hi] at hd
    have hk : e.val - pos.val = (e.val - (pos.val + 1)) + 1 := by scalar_tac
    rw [hd, hk, List.take_succ_cons, List.all_cons]
    split
    · rename_i h48
      split
      · rename_i h95
        have n48 : ¬ i.val = 48 := by simpa using h48
        have n95 : ¬ i.val = 95 := by simpa using h95
        have hz : zero_or_underscore i.val = false := by
          simp only [zero_or_underscore, Spec.Lexical.is]
          simp [n48, n95]
        simp only [WP.spec_ok, hz, Bool.false_and]
      · rename_i h95
        have hz : zero_or_underscore i.val = true := by
          have e95 : i.val = 95 := by simpa using h95
          unfold zero_or_underscore
          rw [e95]
          decide
        step as ⟨pos1, hpos1⟩
        apply WP.spec_mono (only_zeros_loop_eq source e pos1 h)
        intro r hr
        rw [hr, hz, Bool.true_and, hpos1]
    · rename_i h48
      have hz : zero_or_underscore i.val = true := by
        have e48 : i.val = 48 := by simpa using h48
        unfold zero_or_underscore
        rw [e48]
        decide
      step as ⟨pos1, hpos1⟩
      apply WP.spec_mono (only_zeros_loop_eq source e pos1 h)
      intro r hr
      rw [hr, hz, Bool.true_and, hpos1]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [show e.val - pos.val = 0 by scalar_tac, List.take_zero]
    rfl
termination_by e.val - pos.val
decreasing_by all_goals scalar_decr_tac

theorem only_zeros_eq (source : Slice U8) (start e : Usize) (h : e.val ≤ source.length) :
    only_zeros source start e ⦃ b =>
      b = (((specSrc source).drop start.val).take (e.val - start.val)).all zero_or_underscore ⦄ :=
  only_zeros_loop_eq source e start h

end seedbed_python.lexer.number

namespace Proofs.Lexical.Model

open Spec Spec.Lexical

def point_m (v : List Nat) : Except Nat Nat :=
  if is '.' (v.getD 0 0) then shift 1 (fraction_m (v.drop 1)) else exponent_m v

theorem shift_shift (a b : Nat) (m : Except Nat Nat) : shift a (shift b m) = shift (a + b) m := by
  cases m <;> simp [shift, Nat.add_assoc]

end Proofs.Lexical.Model

namespace seedbed_python.lexer.number

open parser Proofs.Lexical.Model

theorem decimal_tail_eq (source : Slice U8) (val : Usize) (h : val.val ≤ source.length) :
    (do
      let after ← skip_byte source val 46#u8 46#u8
      if after > val then lex_fraction source after else lex_exponent source val)
      ⦃ r => specEnd r = to_spec val.val (point_m ((specSrc source).drop val.val)) ⦄ := by
  step with skip_chars source val '.' '.' 46#u8 46#u8 rfl rfl (by decide) (by decide) h as
    ⟨after, ha, hale⟩
  unfold skip_len at ha
  rw [Bool.or_self] at ha
  cases hx : Spec.Lexical.is '.' ((specSrc source).getD val.val 0)
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ha
    have hm : point_m ((specSrc source).drop val.val) = exponent_m ((specSrc source).drop val.val) := by
      unfold point_m
      simp only [Spec.Lexical.drop_getD, Nat.add_zero, hx, Bool.false_eq_true, ↓reduceIte]
    rw [hm]
    split
    · rename_i hgt
      exfalso
      clear * - ha hgt
      scalar_tac
    · exact lex_exponent_eq source val h
  · simp only [hx, ↓reduceIte] at ha
    have hm : point_m ((specSrc source).drop val.val) =
        shift 1 (fraction_m ((specSrc source).drop (val.val + 1))) := by
      unfold point_m
      simp only [Spec.Lexical.drop_getD, Nat.add_zero, List.drop_drop, hx, ↓reduceIte]
    rw [hm, to_spec_shift]
    split
    · rw [← ha]
      exact lex_fraction_eq source after hale
    · rename_i hng
      exfalso
      clear * - ha hng
      scalar_tac

end seedbed_python.lexer.number

namespace seedbed_python.lexer.number

open parser Proofs.Lexical.Model

theorem lex_decimal_eq (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    lex_decimal source start ⦃ r =>
      specEnd r = to_spec start.val (decimal_m ((specSrc source).drop start.val)) ⦄ := by
  unfold lex_decimal
  step as ⟨i, hi⟩
  apply groups_bind source i .Decimal (by scalar_tac)
  · intro e he hle hu
    simp only [radix_pred] at he
    have hEe : start.val + (run dec_digit ((specSrc source).drop (start.val + 1)) + 1) = e.val := by
      rw [← hi]
      clear * - he hi
      scalar_tac
    generalize hEdef : run dec_digit ((specSrc source).drop (start.val + 1)) + 1 = E at hEe
    have hu1 : Spec.Lexical.is '_' ((specSrc source).getD (start.val + E) 0) = false := by
      rw [hEe]
      exact hu
    have hmT : (!float_tail ((specSrc source).getD (start.val + E) 0) &&
        Spec.Lexical.is '0' ((specSrc source).getD start.val 0) &&
        !(List.take E ((specSrc source).drop start.val)).all zero_or_underscore) = false →
        decimal_m ((specSrc source).drop start.val) =
          shift E (point_m ((specSrc source).drop (start.val + E))) := by
      intro hlz
      unfold decimal_m point_m
      simp only [Spec.Lexical.drop_getD, List.drop_drop, Nat.add_zero, hEdef, hu1, hlz,
        Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [shift_shift, Nat.add_assoc]
      · rfl
    have hmZ : (!float_tail ((specSrc source).getD (start.val + E) 0) &&
        Spec.Lexical.is '0' ((specSrc source).getD start.val 0) &&
        !(List.take E ((specSrc source).drop start.val)).all zero_or_underscore) = true →
        decimal_m ((specSrc source).drop start.val) = .error 0 := by
      intro hlz
      unfold decimal_m
      simp only [Spec.Lexical.drop_getD, List.drop_drop, Nat.add_zero, hEdef, hu1, hlz,
        Bool.false_eq_true, ↓reduceIte]
    dsimp only
    step with name.byte_at_getD source e as ⟨i1, hi1⟩
    step with is_float_tail_eq i1 as ⟨b, hb⟩
    rw [← hEe] at hi1
    have htail : (do
        let after ← skip_byte source e 46#u8 46#u8
        if after > e then lex_fraction source after else lex_exponent source e)
        ⦃ r => specEnd r =
          to_spec start.val (shift E (point_m ((specSrc source).drop (start.val + E)))) ⦄ := by
      rw [to_spec_shift, hEe]
      exact decimal_tail_eq source e hle
    split
    · rename_i hbt
      rw [hmT (by rw [← hi1, ← hb, hbt]; rfl)]
      exact htail
    · rename_i hbf
      have hbf' : b = false := by simpa using hbf
      step as ⟨i2, hi2⟩
      have hg := getD_of_lt source start.val h
      rw [← hi2] at hg
      split
      · rename_i h48
        step with only_zeros_eq source start e hle as ⟨b1, hb1⟩
        rw [show e.val - start.val = E by rw [← hEe]; exact Nat.add_sub_cancel_left _ _] at hb1
        split
        · rename_i hb1t
          rw [hmT (by rw [← hi1, ← hb, hbf', hg, h48, ← hb1, hb1t]; decide)]
          exact htail
        · rename_i hb1f
          rw [hmZ (by rw [← hi1, ← hb, hbf', hg, h48, ← hb1, show b1 = false by simpa using hb1f]; decide)]
          step as ⟨le, hle2⟩
          simp only [specEnd, hle2, specErr, to_spec, Nat.add_zero]
      · rename_i h48
        rw [hmT (by rw [← hi1, ← hb, hbf', hg, is_of_ne i2 48#u8 '0' rfl h48]; rfl)]
        exact htail
  · intro e he hu
    simp only [radix_pred] at he
    have hEe : start.val + (run dec_digit ((specSrc source).drop (start.val + 1)) + 1) = e.val := by
      rw [← hi]
      clear * - he hi
      scalar_tac
    generalize hEdef : run dec_digit ((specSrc source).drop (start.val + 1)) + 1 = E at hEe
    have hu1 : Spec.Lexical.is '_' ((specSrc source).getD (start.val + E) 0) = true := by
      rw [hEe]
      exact hu
    have hm : decimal_m ((specSrc source).drop start.val) = .error E := by
      unfold decimal_m
      simp only [Spec.Lexical.drop_getD, List.drop_drop, hEdef, hu1, ↓reduceIte]
    rw [hm]
    apply WP.spec_mono (break_err _)
    intro r hr
    rw [hr]
    simp only [specErr, to_spec, hEe]

theorem lex_prefixed_eq (source : Slice U8) (start : Usize) (radix : Radix)
    (h : start.val ≤ source.length) :
    lex_prefixed source start radix ⦃ r =>
      specEnd r = to_spec start.val (prefixed_m (radix_pred radix) ((specSrc source).drop start.val)) ⦄ := by
  unfold lex_prefixed
  step with skip_chars source start '_' '_' 95#u8 95#u8 rfl rfl (by decide) (by decide) h as
    ⟨first, hf, hfle⟩
  unfold skip_len at hf
  rw [Bool.or_self] at hf
  step with name.byte_at_getD source first as ⟨i, hi⟩
  step with in_radix_eq radix i as ⟨b, hb⟩
  have hcont : ∀ e : Usize, e.val ≤ source.length →
      (do
        let i1 ← cursor.byte_at source e
        let b1 ← cursor.is_digit i1
        if b1 then do
          let le ← invalid e
          ok (core.result.Result.Err le)
        else end_of_number source e) ⦃ r =>
          specEnd r = to_spec e.val (digit_or_end_m ((specSrc source).drop e.val)) ⦄ := by
    intro e hle
    step with name.byte_at_getD source e as ⟨i1, hi1⟩
    step with is_digit_eq i1 as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      have hm : digit_or_end_m ((specSrc source).drop e.val) = .error 0 := by
        unfold digit_or_end_m
        simp only [Spec.Lexical.drop_getD, Nat.add_zero, ← hi1, ← hb1, hb1t, ↓reduceIte]
      rw [hm]
      step as ⟨le, hle2⟩
      simp only [specEnd, hle2, specErr, to_spec, Nat.add_zero]
    · rename_i hb1f
      have hm : digit_or_end_m ((specSrc source).drop e.val) = end_m ((specSrc source).drop e.val) := by
        unfold digit_or_end_m
        simp only [Spec.Lexical.drop_getD, Nat.add_zero, ← hi1, ← hb1, show b1 = false by simpa using hb1f,
          Bool.false_eq_true, ↓reduceIte]
      rw [hm]
      exact end_of_number_eq source e hle
  cases hx : Spec.Lexical.is '_' ((specSrc source).getD start.val 0)
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hf
    rw [hf] at hi
    have hx' : Spec.Lexical.is '_' i.val = false := by
      rw [hi]
      exact hx
    split
    · rename_i hbt
      have hm : prefixed_m (radix_pred radix) ((specSrc source).drop start.val) =
          groups (radix_pred radix) ((specSrc source).drop start.val) digit_or_end_m := by
        unfold prefixed_m
        simp only [Spec.Lexical.drop_getD, Nat.add_zero, ← hi, hx', ← hb, hbt, Bool.false_eq_true,
          ↓reduceIte]
      rw [hm, ← hf]
      apply groups_bind_m source first radix hfle
      · intro e hle
        exact hcont e hle
      · intro x
        exact break_err x
    · rename_i hbf
      have hm : prefixed_m (radix_pred radix) ((specSrc source).drop start.val) = .error 0 := by
        unfold prefixed_m
        simp only [Spec.Lexical.drop_getD, Nat.add_zero, ← hi, hx', ← hb, show b = false by simpa using hbf,
          Bool.false_eq_true, ↓reduceIte]
      rw [hm]
      step as ⟨le, hle2⟩
      simp only [specEnd, hle2, specErr, to_spec, hf, Nat.add_zero]
  · simp only [hx, ↓reduceIte] at hf
    rw [hf] at hi
    split
    · rename_i hbt
      have hm : prefixed_m (radix_pred radix) ((specSrc source).drop start.val) =
          shift 1 (groups (radix_pred radix) ((specSrc source).drop (start.val + 1)) digit_or_end_m) := by
        unfold prefixed_m
        simp only [Spec.Lexical.drop_getD, Nat.add_zero, List.drop_drop, hx, ← hi, ← hb, hbt, ↓reduceIte]
      rw [hm, to_spec_shift, ← hf]
      apply groups_bind_m source first radix hfle
      · intro e hle
        exact hcont e hle
      · intro x
        exact break_err x
    · rename_i hbf
      have hm : prefixed_m (radix_pred radix) ((specSrc source).drop start.val) = .error 1 := by
        unfold prefixed_m
        simp only [Spec.Lexical.drop_getD, Nat.add_zero, hx, ← hi, ← hb, show b = false by simpa using hbf,
          Bool.false_eq_true, ↓reduceIte]
      rw [hm]
      step as ⟨le, hle2⟩
      simp only [specEnd, hle2, specErr, to_spec, hf]

theorem lex_number_model (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    lex_number source start ⦃ r =>
      specEnd r = to_spec start.val (number_m ((specSrc source).drop start.val)) ⦄ := by
  unfold lex_number
  step as ⟨first, hfirst⟩
  have hg := getD_of_lt source start.val h
  rw [← hfirst] at hg
  split
  · rename_i h46
    have hd : Spec.Lexical.is '.' first.val = true := by
      rw [h46]
      rfl
    have hm : number_m ((specSrc source).drop start.val) =
        shift 1 (fraction_m ((specSrc source).drop (start.val + 1))) := by
      unfold number_m
      simp only [Spec.Lexical.drop_getD, Nat.add_zero, List.drop_drop, hg, hd, ↓reduceIte]
    rw [hm, to_spec_shift]
    step as ⟨i, hi⟩
    rw [← hi]
    exact lex_fraction_eq source i (by clear * - hi h; scalar_tac)
  · rename_i h46
    have hd : Spec.Lexical.is '.' first.val = false := is_of_ne first 46#u8 '.' rfl h46
    split
    · rename_i h48
      have hz : Spec.Lexical.is '0' first.val = true := by
        rw [h48]
        rfl
      step as ⟨i, hi⟩
      step with name.byte_at_getD source i as ⟨b1, hb1⟩
      step with prefix_radix_eq b1 as ⟨o, ho, hon⟩
      rw [hb1, hi] at ho
      cases o with
      | none =>
        have hm : number_m ((specSrc source).drop start.val) = decimal_m ((specSrc source).drop start.val) := by
          unfold number_m
          simp only [Spec.Lexical.drop_getD, Nat.add_zero, hg, hd, hz, ← ho, Option.map_none,
            Bool.false_eq_true, ↓reduceIte]
        rw [hm]
        exact lex_decimal_eq source start h
      | some r =>
        have hm : number_m ((specSrc source).drop start.val) =
            shift 2 (prefixed_m (radix_pred r) ((specSrc source).drop (start.val + 2))) := by
          unfold number_m
          simp only [Spec.Lexical.drop_getD, Nat.add_zero, List.drop_drop, hg, hd, hz, ← ho,
            Option.map_some, Bool.false_eq_true, ↓reduceIte]
        rw [hm, to_spec_shift]
        have hlt : i.val < source.length := by
          rcases Nat.lt_or_ge i.val source.length with g | g
          · exact g
          · exfalso
            apply hon (by simp)
            rw [hb1, List.getD_eq_default _ _ (by clear * - g; simp only [specSrc, List.length_map]; scalar_tac)]
        step as ⟨j, hj⟩
        rw [← hj]
        exact lex_prefixed_eq source j r (by clear * - hlt hj hi; scalar_tac)
    · rename_i h48
      have hz : Spec.Lexical.is '0' first.val = false := is_of_ne first 48#u8 '0' rfl h48
      have hm : number_m ((specSrc source).drop start.val) = decimal_m ((specSrc source).drop start.val) := by
        unfold number_m
        simp only [Spec.Lexical.drop_getD, Nat.add_zero, hg, hd, hz, Bool.false_eq_true, ↓reduceIte]
      rw [hm]
      simp only [bind_ok]
      exact lex_decimal_eq source start h

end seedbed_python.lexer.number
