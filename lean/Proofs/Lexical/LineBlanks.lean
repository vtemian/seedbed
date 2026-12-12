import Proofs.Lexical.DeclarationScan
import Proofs.Lexical.MiddleCases
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re Proofs.Lexical.Strings Proofs.Lexical.Middles
open seedbed_python seedbed_python.lexer seedbed_python.parser

theorem getD_val (source : Slice U8) (i : Nat) :
    (specSrc source).getD i 0 = (source.val[i]!).val := by
  rcases Nat.lt_or_ge i source.length with g | g
  · exact name.specSrc_getD source i g
  · rw [cursor.getElem!_eq_zero source i g]
    have g' : (specSrc source).length ≤ i := by rw [specSrc_length]; exact g
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none g']

theorem getD_past (s : List Nat) (i : Nat) (h : s.length ≤ i) : s.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem lt_of_getD_ne (s : List Nat) (i : Nat) (h : s.getD i 0 ≠ 0) : i < s.length := by
  rcases Nat.lt_or_ge i s.length with g | g
  · exact g
  · exact absurd (getD_past s i g) h

theorem newline_at (s : List Nat) (i : Nat) :
    newline.longest (s.drop i) =
      if s.getD i 0 = 13 ∧ s.getD (i + 1) 0 = 10 then some 2
      else if s.getD i 0 = 10 ∨ s.getD i 0 = 13 then some 1 else none := by
  rcases Nat.lt_or_ge i s.length with g | g
  · have hv : s.getD (i + 1) 0 = (s.drop (i + 1)).getD 0 0 := by rw [drop_getD]
    rw [drop_cons_getD s i g, hv]
    generalize s.getD i 0 = a
    generalize s.drop (i + 1) = v
    by_cases h1 : a = 13 ∧ v.getD 0 0 = 10
    · obtain ⟨rfl, h2⟩ := h1
      rcases v with _ | ⟨c, v⟩
      · simp at h2
      · simp only [List.getD_cons_zero] at h2
        subst h2
        rw [newline_crlf]
        simp
    · by_cases h2 : a = 10 ∨ a = 13
      · have h3 : a = 10 ∨ (a = 13 ∧ v.getD 0 0 ≠ 10) := by
          rcases h2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, fun h' => h1 ⟨h, h'⟩⟩
        rw [newline_one a v h3]
        simp only [h1, h2, ↓reduceIte]
      · have h10 : a ≠ 10 := fun h => h2 (Or.inl h)
        have h13 : a ≠ 13 := fun h => h2 (Or.inr h)
        rw [newline_none a v h10 h13]
        simp only [h1, h2, ↓reduceIte]
  · rw [List.drop_eq_nil_of_le g, getD_past s i g, getD_past s (i + 1) (Nat.le_succ_of_le g),
      longest_nil, newline_nullable]
    simp

theorem newline_room (s : List Nat) (j : Nat) (h : j ≤ s.length) :
    j + (newline.longest (s.drop j)).getD 0 ≤ s.length := by
  cases hn : newline.longest (s.drop j) with
  | none => simpa using h
  | some n =>
    have g := longest_le_length _ _ _ hn
    simp only [List.length_drop, Option.getD_some] at g ⊢
    scalar_tac

theorem line_end_width_eq (source : Slice U8) (pos : Usize) :
    cursor.line_end_width source pos ⦃ w =>
      w.val = (newline.longest ((specSrc source).drop pos.val)).getD 0 ⦄ := by
  apply WP.spec_mono (cursor.line_end_width_spec source pos)
  intro w hw
  rw [newline_at, getD_val, getD_val]
  simp only [ne_eq, u8_eq_iff] at hw
  generalize (source.val[pos.val]!).val = a at hw ⊢
  generalize (source.val[pos.val + 1]!).val = b at hw ⊢
  rcases hw with ⟨h0, h1, h2⟩ | ⟨h1, h10⟩ | ⟨h1, h13, h10⟩ | ⟨h2, h13, h10⟩
  · simp_all
  · simp_all
  · simp_all
  · simp_all

theorem explicit_joining_eq : explicit_joining = seq (char (is '\\')) newline := by
  unfold explicit_joining
  rw [lit_one "\\" '\\' (by decide)]
  rfl

theorem explicit_joining_nullable : explicit_joining.nullable = false := by
  rw [explicit_joining_eq]
  rfl

theorem joining_at (s : List Nat) (i : Nat) (h : s.getD i 0 = 92) :
    explicit_joining.longest (s.drop i) = (newline.longest (s.drop (i + 1))).map (· + 1) := by
  have g : i < s.length := lt_of_getD_ne s i (by rw [h]; decide)
  rw [drop_cons_getD s i g, h, explicit_joining_eq, longest_seq_char_cons]
  simp [is_backslash]

theorem line_joining_ok (s : List Nat) (i n : Nat) (h : line_joining s i = .ok n) :
    i < n ∧ n < s.length := by
  unfold line_joining at h
  split at h
  next m hm =>
    split at h
    · cases h
    · next hj =>
      cases h
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · obtain ⟨_, ha, _⟩ := (longest_eq_some _ _ _).1 hm
          rw [h0, List.take_zero, accepts_nil, explicit_joining_nullable] at ha
          cases ha
        · exact h0
      simp only [joined_at_end_of_input, decide_eq_true_eq, Nat.not_le] at hj
      exact ⟨Nat.lt_add_of_pos_right hm0, hj⟩
  next => cases h

theorem continuation_end_eq (source : Slice U8) (k : Usize)
    (hb : (specSrc source).getD k.val 0 = 92) :
    cursor.continuation_end source k ⦃ r => specEnd r = line_joining (specSrc source) k.val ⦄ := by
  have hk : k.val < source.length := name.lt_of_getD source k.val (by rw [hb]; decide)
  unfold cursor.continuation_end line_joining
  rw [joining_at _ _ hb]
  step as ⟨i, hi⟩
  step with line_end_width_eq as ⟨w, hw⟩
  have hi' : i.val = k.val + 1 := by scalar_tac
  rw [hi'] at hw
  have hroom := newline_room (specSrc source) (k.val + 1) (by rw [specSrc_length]; scalar_tac)
  rw [specSrc_length] at hroom
  have hnl := newline_at (specSrc source) (k.val + 1)
  generalize newline.longest ((specSrc source).drop (k.val + 1)) = N at hw hroom hnl ⊢
  step as ⟨e, he⟩
  rcases N with _ | n
  · have hw0 : w = 0#usize := UScalar.eq_of_val_eq (by rw [hw]; rfl)
    simp [hw0, specEnd, specErr]
  · have hn : n = 1 ∨ n = 2 := by
      split_ifs at hnl
      · simp only [Option.some.injEq] at hnl
        exact Or.inr hnl
      · simp only [Option.some.injEq] at hnl
        exact Or.inl hnl
    simp only [Option.getD_some] at hw
    have hw0 : ¬ w = 0#usize := by
      intro h0
      rw [h0] at hw
      rcases hn with rfl | rfl <;> simp at hw
    simp only [hw0, ↓reduceIte, Option.map_some, joined_at_end_of_input, specSrc_length]
    split
    · next hge =>
      have g : source.length ≤ k.val + (n + 1) := by scalar_tac
      simp [g, specEnd, specErr]
    · next hge =>
      have g : ¬ source.length ≤ k.val + (n + 1) := by scalar_tac
      simp only [g, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, specEnd,
        Except.ok.injEq]
      scalar_tac

theorem whitespace_eq (b : Nat) : whitespace b = (b == 32 || b == 9 || b == 12) := by
  apply Bool.eq_iff_iff.2
  simp [whitespace, oneOf, is]

theorem starts_gap_eq (byte : U8) :
    cursor.starts_gap byte ⦃ g => g = (whitespace byte.val || byte.val == 92) ⦄ := by
  unfold cursor.starts_gap cursor.is_blank
  simp only [cursor.FORM_FEED, whitespace_eq, u8_eq_iff]
  by_cases h1 : byte.val = 32 <;> by_cases h2 : byte.val = 9 <;> by_cases h3 : byte.val = 12 <;>
    by_cases h4 : byte.val = 92 <;> simp_all

theorem skip_blank_eq (source : Slice U8) (pos : Usize) (hp : pos.val < source.length) :
    cursor.skip_blank source pos ⦃ r => specEnd r =
      if (specSrc source).getD pos.val 0 = 92 then line_joining (specSrc source) pos.val
      else .ok (pos.val + 1) ⦄ := by
  unfold cursor.skip_blank
  step with index_getD source pos hp as ⟨b, hb⟩
  simp only [u8_eq_iff]
  split
  next h92 =>
    have g : (specSrc source).getD pos.val 0 = 92 := by rw [← hb, h92]; rfl
    simp only [g, ↓reduceIte]
    exact continuation_end_eq source pos g
  next h92 =>
    have g : ¬ (specSrc source).getD pos.val 0 = 92 := by rw [← hb]; exact h92
    step as ⟨e, he⟩
    simp only [g, ↓reduceIte, specEnd, Except.ok.injEq]
    scalar_tac

theorem between_step (s : List Nat) (f i : Nat) (hi : i < s.length) :
    between_tokens s (f + 1) i =
      if whitespace (s.getD i 0) then between_tokens s f (i + 1)
      else if is '\\' (s.getD i 0) then (line_joining s i).bind (between_tokens s f)
      else .ok i := by
  simp only [between_tokens]
  rw [drop_cons_getD s i hi]

theorem between_past (s : List Nat) (f i : Nat) (hi : s.length ≤ i) :
    between_tokens s f i = .ok i := by
  cases f with
  | zero => rfl
  | succ f =>
    simp only [between_tokens]
    rw [List.drop_eq_nil_of_le hi]

theorem scan_blanks_loop_eq (source : Slice U8) (pos : Usize) (fuel : Nat)
    (hf : source.length - pos.val ≤ fuel) :
    cursor.scan_blanks_loop source pos ⦃ r =>
      specEnd r = between_tokens (specSrc source) fuel pos.val ⦄ := by
  unfold cursor.scan_blanks_loop
  dsimp only
  split
  next hlt =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by scalar_tac⟩
    have hlt' : pos.val < (specSrc source).length := by rw [specSrc_length]; exact hlt
    rw [between_step _ f _ hlt']
    step with index_getD source pos hlt as ⟨b, hb⟩
    step with starts_gap_eq as ⟨g, hg⟩
    rw [hb] at hg
    split
    next hgt =>
      step with skip_blank_eq source pos hlt as ⟨r, hr⟩
      step as ⟨cf, hcf⟩
      generalize ha : (specSrc source).getD pos.val 0 = a at hg hr ⊢
      rcases r with e | x
      · rw [cf_of_ok _ cf hcf]
        simp only [specEnd] at hr
        have hb2 : pos.val < e.val ∧ e.val ≤ source.length ∧
            (if whitespace a then between_tokens (specSrc source) f (pos.val + 1)
              else if is '\\' a then
                (line_joining (specSrc source) pos.val).bind (between_tokens (specSrc source) f)
              else .ok pos.val) = between_tokens (specSrc source) f e.val := by
          by_cases h92 : a = 92
          · simp only [h92, ↓reduceIte] at hr
            have hj := line_joining_ok _ _ _ hr.symm
            rw [specSrc_length] at hj
            rw [h92, ← hr]
            refine ⟨hj.1, Nat.le_of_lt hj.2, ?_⟩
            simp only [whitespace_eq, is_backslash]
            rfl
          · simp only [h92, ↓reduceIte, Except.ok.injEq] at hr
            have hw : whitespace a = true := by
              cases hwa : whitespace a
              · rw [hgt, hwa] at hg
                simp only [Bool.false_or] at hg
                exact absurd (beq_iff_eq.mp hg.symm) h92
              · rfl
            rw [hw, hr]
            refine ⟨by scalar_tac, by scalar_tac, ?_⟩
            simp
        apply WP.spec_mono (scan_blanks_loop_eq source e f (by scalar_tac))
        intro r hr2
        rw [hr2, hb2.2.2]
      · rw [cf_of_err _ cf hcf]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specEnd]
        by_cases h92 : a = 92
        · simp only [h92, ↓reduceIte] at hr
          rw [h92, ← hr]
          simp only [whitespace_eq, is_backslash]
          rfl
        · simp only [h92, ↓reduceIte, specEnd, reduceCtorEq] at hr
    next hgt =>
      simp only [WP.spec_ok, specEnd]
      generalize ha : (specSrc source).getD pos.val 0 = a at hg ⊢
      have h1 : whitespace a = false := by
        cases hwa : whitespace a
        · rfl
        · exact absurd (by rw [hg, hwa]; rfl) hgt
      have h2 : is '\\' a = false := by
        rw [is_backslash]
        cases h92 : a == 92
        · rfl
        · exact absurd (by rw [hg, h92, Bool.or_true]) hgt
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
  next hlt =>
    simp only [WP.spec_ok, specEnd]
    rw [between_past _ _ _ (by rw [specSrc_length]; scalar_tac)]
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem scan_blanks_eq (source : Slice U8) (start : Usize) :
    cursor.scan_blanks source start ⦃ r =>
      specEnd r = between_tokens (specSrc source) (specSrc source).length start.val ⦄ :=
  scan_blanks_loop_eq source start _ (by rw [specSrc_length]; exact Nat.sub_le _ _)

theorem between_tokens_fuel (s : List Nat) (f g i : Nat) (hf : s.length - i ≤ f)
    (hg : s.length - i ≤ g) : between_tokens s f i = between_tokens s g i := by
  induction f generalizing g i with
  | zero => rw [between_past s 0 i (by scalar_tac), between_past s g i (by scalar_tac)]
  | succ f ih =>
    rcases Nat.lt_or_ge i s.length with hi | hi
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by scalar_tac⟩
      rw [between_step s f i hi, between_step s g' i hi]
      split
      · exact ih g' (i + 1) (by scalar_tac) (by scalar_tac)
      · split
        · cases hj : line_joining s i with
          | error e => rfl
          | ok n =>
            have hn := line_joining_ok s i n hj
            exact ih g' n (by scalar_tac) (by scalar_tac)
        · rfl
    · rw [between_past s _ i hi, between_past s g i hi]

end Proofs.Lexical.Lines
