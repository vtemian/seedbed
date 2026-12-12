import Aeneas
import SeedbedPython.Funs
import Proofs.Name
import Proofs.Lexical.Bridge
import Proofs.Lexical.Decode
import Proofs.Lexical.Xid
import Proofs.Lexical.Keywords
open Aeneas Aeneas.Std Result

namespace Spec.Lexical

theorem name_start_low (c : Nat) (h : c < 128) :
    name_start c = (between 'a' 'z' c || between 'A' 'Z' c || is '_' c) := by
  simp [name_start, Nat.not_le.2 h]

theorem name_start_high (c : Nat) (h : 128 ≤ c) : name_start c = xid_start c := by
  simp [name_start, between, is, h, show ¬ c ≤ 122 by scalar_tac, show ¬ c ≤ 90 by scalar_tac,
    show c ≠ 95 by scalar_tac]

theorem name_continue_low (c : Nat) (h : c < 128) :
    name_continue c = (name_start c || between '0' '9' c) := by
  simp [name_continue, Nat.not_le.2 h]

theorem name_continue_high (c : Nat) (h : 128 ≤ c) : name_continue c = xid_continue c := by
  have hd : between '0' '9' c = false := by
    simp [between, show ¬ c ≤ 57 by scalar_tac]
  simp only [name_continue, name_start_high c h, hd, h, decide_true, Bool.true_and, Bool.or_false]
  cases hs : xid_start c
  · rfl
  · rw [xid_continue_of_start c hs]
    rfl

theorem digit_eq (x : Nat) : between '0' '9' x = decide (48 ≤ x ∧ x ≤ 57) := by
  simp [between]

theorem decode_high (w : List Nat) (c n : Nat) (h : decode w = some (c, n))
    (hw : 0x80 ≤ w.getD 0 0) : 0x80 ≤ c := by
  have := decode_some_bytes w c n h
  scalar_tac

theorem take_takeWhile_map (l : List (Nat × Nat)) (p : Nat → Bool) :
    l.take ((l.map Prod.fst).takeWhile p).length = l.takeWhile (fun q => p q.1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.takeWhile_cons]
    cases h : p a.1
    · simp
    · simp [ih]

end Spec.Lexical

namespace seedbed_python.lexer.name

open parser

theorem specSrc_drop (source : Slice U8) (pos : Nat) (h : pos < source.length) :
    (specSrc source).drop pos = (source.val[pos]'(by scalar_tac)).val :: (specSrc source).drop (pos + 1) := by
  have h' : pos < (specSrc source).length := by simp only [specSrc, List.length_map]; scalar_tac
  rw [List.drop_eq_getElem_cons h']
  simp [specSrc]

theorem specSrc_drop_end (source : Slice U8) (pos : Nat) (h : source.length ≤ pos) :
    (specSrc source).drop pos = [] := by
  apply List.drop_eq_nil_of_le
  simp only [specSrc, List.length_map]
  scalar_tac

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

theorem from_bool_val (b : Bool) :
    (core.convert.num.FromUsizeBool.from b).val = if b then 1 else 0 := by
  cases b <;> simp [core.convert.num.FromUsizeBool.from]

theorem start_width_eq (source : Slice U8) (pos : Usize) (hp : pos.val < source.length) :
    start_width source pos ⦃ w => w.val =
      match (Spec.Lexical.characters ((specSrc source).drop pos.val)).head? with
      | some (c, n) => if Spec.Lexical.name_start c then n else 0
      | none => 0 ⦄ := by
  unfold start_width
  step as ⟨byte, hbyte⟩
  have hd := specSrc_drop source pos.val hp
  rw [← hbyte] at hd
  rw [hd]
  split
  · rename_i hlt
    have hlt' : byte.val < 0x80 := by scalar_tac
    step with is_name_start_eq as ⟨b, hb⟩
    rw [Spec.Lexical.characters_of_decode _ _ _ (Spec.Lexical.decode_ascii _ _ hlt'),
      List.head?_cons]
    dsimp only
    rw [Spec.Lexical.name_start_low _ hlt', ← hb, from_bool_val]
  · have hb128 : 0x80 ≤ (source.val[pos.val]!).val := by
      rw [getElem!_pos source.val pos.val (by scalar_tac), ← hbyte]
      scalar_tac
    step with decode_spec_eq source pos hp hb128 as ⟨o, ho⟩
    rw [hd] at ho
    rcases o with _ | ⟨code, width⟩
    · simp only [Option.map_none] at ho
      simp only [WP.spec_ok]
      rw [Spec.Lexical.characters_of_decode_none _ ho.symm]
      rfl
    · simp only [Option.map_some] at ho
      have hge : 0x80 ≤ code.val :=
        Spec.Lexical.decode_high _ _ _ ho.symm (by simp only [List.getD_cons_zero]; scalar_tac)
      rw [Spec.Lexical.characters_of_decode _ _ _ ho.symm, List.head?_cons]
      dsimp only
      rw [Spec.Lexical.name_start_high _ hge]
      step with xid_start_eq as ⟨s, hs1, hs2⟩
      step with in_ranges_eq s code hs1 as ⟨b, hb⟩
      rw [← hs2, ← hb]
      split
      · simp only [WP.spec_ok]
      · simp only [WP.spec_ok]
        rfl

theorem continue_width_eq (source : Slice U8) (pos : Usize) (hp : pos.val < source.length) :
    continue_width source pos ⦃ w => w.val =
      match (Spec.Lexical.characters ((specSrc source).drop pos.val)).head? with
      | some (c, n) => if Spec.Lexical.name_continue c then n else 0
      | none => 0 ⦄ := by
  unfold continue_width
  step as ⟨byte, hbyte⟩
  have hd := specSrc_drop source pos.val hp
  rw [← hbyte] at hd
  rw [hd]
  split
  · rename_i hlt
    have hlt' : byte.val < 0x80 := by scalar_tac
    step with is_name_continue_eq as ⟨b, hb⟩
    rw [Spec.Lexical.characters_of_decode _ _ _ (Spec.Lexical.decode_ascii _ _ hlt'),
      List.head?_cons]
    dsimp only
    rw [Spec.Lexical.name_continue_low _ hlt', Spec.Lexical.name_start_low _ hlt',
      ← hb, from_bool_val]
  · have hb128 : 0x80 ≤ (source.val[pos.val]!).val := by
      rw [getElem!_pos source.val pos.val (by scalar_tac), ← hbyte]
      scalar_tac
    step with decode_spec_eq source pos hp hb128 as ⟨o, ho⟩
    rw [hd] at ho
    rcases o with _ | ⟨code, width⟩
    · simp only [Option.map_none] at ho
      simp only [WP.spec_ok]
      rw [Spec.Lexical.characters_of_decode_none _ ho.symm]
      rfl
    · simp only [Option.map_some] at ho
      have hge : 0x80 ≤ code.val :=
        Spec.Lexical.decode_high _ _ _ ho.symm (by simp only [List.getD_cons_zero]; scalar_tac)
      rw [Spec.Lexical.characters_of_decode _ _ _ ho.symm, List.head?_cons]
      dsimp only
      rw [Spec.Lexical.name_continue_high _ hge]
      step with xid_continue_eq as ⟨s, hs1, hs2⟩
      step with in_ranges_eq s code hs1 as ⟨b, hb⟩
      rw [← hs2, ← hb]
      split
      · simp only [WP.spec_ok]
      · simp only [WP.spec_ok]
        rfl

theorem scan_name_loop_eq (source : Slice U8) (pos : Usize) :
    scan_name_loop source pos ⦃ r => r.val = pos.val +
      (((Spec.Lexical.characters ((specSrc source).drop pos.val)).takeWhile
        (fun q => Spec.Lexical.name_continue q.1)).map Prod.snd).sum ⦄ := by
  unfold scan_name_loop
  dsimp only
  split
  · rename_i hlt
    step with continue_width_eq source pos hlt as ⟨w, hw⟩
    cases hd : Spec.Lexical.decode ((specSrc source).drop pos.val) with
    | none =>
      rw [Spec.Lexical.characters_of_decode_none _ hd] at hw ⊢
      simp only [List.head?_nil] at hw
      split
      · simp
      · scalar_tac
    | some p =>
      obtain ⟨c, n⟩ := p
      obtain ⟨hn1, hn4, hnl⟩ := Spec.Lexical.decode_width _ _ _ hd
      simp only [List.length_drop, specSrc, List.length_map] at hnl
      rw [Spec.Lexical.characters_of_decode _ _ _ hd] at hw ⊢
      simp only [List.head?_cons] at hw
      by_cases hc : Spec.Lexical.name_continue c
      · simp only [hc, ↓reduceIte] at hw
        simp only [List.takeWhile_cons, hc, ↓reduceIte, List.map_cons, List.sum_cons]
        split
        · scalar_tac
        · step as ⟨pos1, hpos1⟩
          have e : pos1.val = pos.val + n := by scalar_tac
          apply WP.spec_mono (scan_name_loop_eq source pos1)
          intro r hr
          rw [hr, List.drop_drop, e]
          scalar_tac
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw
        simp only [List.takeWhile_cons, hc, Bool.false_eq_true, ↓reduceIte, List.map_nil,
          List.sum_nil]
        split
        · simp
        · scalar_tac
  · simp only [WP.spec_ok]
    rw [specSrc_drop_end source pos.val (by scalar_tac)]
    simp [Spec.Lexical.characters, Spec.Lexical.characters.go]
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem lex_name_eq (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    lex_name source start ⦃ r =>
      specEnd r = (Spec.Lexical.identifiers (specSrc source) start.val).map Spec.Tok.stop ⦄ := by
  unfold lex_name
  step with start_width_eq source start h as ⟨w, hw⟩
  unfold Spec.Lexical.identifiers
  dsimp only
  cases hd : Spec.Lexical.decode ((specSrc source).drop start.val) with
  | none =>
    rw [Spec.Lexical.characters_of_decode_none _ hd] at hw ⊢
    simp only [List.head?_nil] at hw
    split
    · simp only [WP.spec_ok, List.map_nil, Spec.Lexical.NAME_longest_nil]
      rfl
    · scalar_tac
  | some p =>
    obtain ⟨c, n⟩ := p
    obtain ⟨hn1, hn4, hnl⟩ := Spec.Lexical.decode_width _ _ _ hd
    simp only [List.length_drop, specSrc, List.length_map] at hnl
    rw [Spec.Lexical.characters_of_decode _ _ _ hd] at hw ⊢
    simp only [List.head?_cons] at hw
    simp only [List.map_cons, Spec.Lexical.NAME_longest_cons]
    by_cases hc : Spec.Lexical.name_start c
    · simp only [hc, ↓reduceIte] at hw ⊢
      split
      · scalar_tac
      · step as ⟨i, hi⟩
        step with scan_name_loop_eq source i as ⟨e, he⟩
        rw [List.take_succ_cons, List.map_cons, List.sum_cons,
          Spec.Lexical.take_takeWhile_map, List.drop_drop]
        simp only [specEnd, Except.map, Except.ok.injEq]
        rw [he, hi, hw]
        scalar_tac
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw ⊢
      split
      · simp only [WP.spec_ok]
        rfl
      · scalar_tac

end seedbed_python.lexer.name
