import Proofs.Lexical.NumberPrefix

namespace Proofs.Lexical.NumberCanon

open Spec.Lexical Re Model

theorem getD_drop (w : List Nat) (a i : Nat) : (w.drop a).getD i 0 = w.getD (a + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem drop_cons_of_getD (v : List Nat) (a c : Nat) (h : v.getD a 0 = c) (hc : c ≠ 0) :
    v.drop a = c :: v.drop (a + 1) := by
  rcases Nat.lt_or_ge a v.length with ha | ha
  · rw [List.drop_eq_getElem_cons ha]
    congr
    rw [← h]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ha] at h
    exact absurd h hc

theorem shift_zero (x : Except Nat Nat) : shift 0 x = x := by
  cases x <;> simp [shift]

theorem shift_shift (a b : Nat) (x : Except Nat Nat) : shift a (shift b x) = shift (a + b) x := by
  cases x <;> simp [shift, Nat.add_assoc]

theorem shift_end_congr (w : List Nat) (a b c d : Nat) (h1 : a = b) (h2 : c = d) :
    shift a (end_m (w.drop c)) = shift b (end_m (w.drop d)) := by
  subst h1
  subst h2
  rfl

theorem keyword_not (c : Nat) (v : List Nat) (h : dec_digit c = true ∨ c = 95) :
    keyword_after_number (c :: v) = false := by
  have hc : c ≠ 97 ∧ c ≠ 101 ∧ c ≠ 102 ∧ c ≠ 110 ∧ c ≠ 111 ∧ c ≠ 105 := by
    rcases h with h | rfl
    · simp [dec_digit, between] at h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac
    · decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  simp [keyword_after_number, ascii, List.isPrefixOf, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
    Ne.symm h5, Ne.symm h6]

theorem end_m_bad (c : Nat) (v : List Nat) (h : dec_digit c = true ∨ c = 95) : end_m (c :: v) = .error 0 := by
  have ha : ascii_name_character c = true := by
    rcases h with h | rfl
    · simp only [dec_digit] at h
      simp [ascii_name_character, h]
    · decide
  unfold end_m
  rw [keyword_not c v h]
  simp [ha]

theorem end_m_under (v : List Nat) : end_m (95 :: v) = .error 0 := end_m_bad 95 v (Or.inr rfl)

theorem digit_or_end_eq (v : List Nat) : digit_or_end_m v = end_m v := by
  unfold digit_or_end_m
  cases v with
  | nil => rfl
  | cons c v =>
    simp only [List.getD_cons_zero]
    cases h : dec_digit c
    · rfl
    · rw [end_m_bad c v (Or.inl h)]
      rfl

theorem groups_eq (p : Nat → Bool) (next : List Nat → Except Nat Nat) (hn : ∀ y, next (95 :: y) = .error 0)
    (v : List Nat) : groups p v next = shift (Model.run p v) (next (v.drop (Model.run p v))) := by
  unfold groups
  split
  · rename_i h
    have h95 : v.getD (Model.run p v) 0 = 95 := by simpa [is] using h
    rw [drop_cons_of_getD v (Model.run p v) 95 h95 (by decide), hn]
    rfl
  · rfl

theorem imaginary_eq (v : List Nat) : imaginary_m v = shift (jq v) (end_m (v.drop (jq v))) := by
  unfold imaginary_m jq
  have e : (is 'j' (v.getD 0 0) || is 'J' (v.getD 0 0)) = jP (v.getD 0 0) := rfl
  rw [e]
  cases jP (v.getD 0 0)
  · simp [shift_zero]
  · rfl

theorem imaginary_under (y : List Nat) : imaginary_m (95 :: y) = .error 0 := by
  rw [imaginary_eq]
  simp only [jq, List.getD_cons_zero]
  rw [show jP 95 = false from rfl]
  simp [shift_zero, end_m_under]

theorem exponent_under (y : List Nat) : exponent_m (95 :: y) = .error 0 := by
  unfold exponent_m
  simp only [List.getD_cons_zero]
  rw [show (is 'e' 95 || is 'E' 95) = false from rfl]
  exact imaginary_under y

def expSpecial (x : List Nat) : Prop :=
  eP (x.getD 0 0) = true ∧ sP (x.getD 1 0) = true ∧ dec_digit (x.getD 2 0) = false

def es2 (x : List Nat) : Option Nat := if eP (x.getD 0 0) && sP (x.getD 1 0) then some 2 else none

theorem exponent_special (x : List Nat) (h : expSpecial x) : exponent_m x = .error 2 := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold exponent_m
  rw [show (is 'e' (x.getD 0 0) || is 'E' (x.getD 0 0)) = eP (x.getD 0 0) from rfl,
    show (is '+' (x.getD 1 0) || is '-' (x.getD 1 0)) = sP (x.getD 1 0) from rfl, h0, h1, h2]
  rfl

theorem ej_special (x : List Nat) (h : expSpecial x) : ej x = 0 := by
  obtain ⟨h0, h1, h2⟩ := h
  have hex : ex x = none := by
    unfold ex r1
    simp only [getD_drop, Nat.add_zero, h0, h1, h2, ↓reduceIte, Bool.false_eq_true, Option.map_none]
  unfold ej
  rw [hex, jq_of_eP x h0]

theorem es2_special (x : List Nat) (h : expSpecial x) : es2 x = some 2 := by
  obtain ⟨h0, h1, _⟩ := h
  unfold es2
  rw [h0, h1]
  rfl

theorem run_pos (p : Nat → Bool) (u : List Nat) (hp0 : p 0 = false) (h : p (u.getD 0 0) = true) :
    1 ≤ Model.run p u := by
  cases u with
  | nil => simp [hp0] at h
  | cons c u =>
    simp only [List.getD_cons_zero] at h
    rw [Re.run_cons_pos p c u h]
    scalar_tac

theorem exponent_normal (x : List Nat) (h : ¬ expSpecial x) :
    exponent_m x = shift (ej x) (end_m (x.drop (ej x))) ∧
      (es2 x = some 2 → 2 < ej x) := by
  unfold exponent_m
  rw [show (is 'e' (x.getD 0 0) || is 'E' (x.getD 0 0)) = eP (x.getD 0 0) from rfl,
    show (is '+' (x.getD 1 0) || is '-' (x.getD 1 0)) = sP (x.getD 1 0) from rfl]
  cases h0 : eP (x.getD 0 0)
  · have hex : ex x = none := by
      unfold ex
      rw [h0]
      rfl
    have hes : es2 x = none := by
      unfold es2
      rw [h0]
      rfl
    refine ⟨?_, fun h => by rw [hes] at h; cases h⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [imaginary_eq]
    unfold ej
    rw [hex]
  · cases h1 : sP (x.getD 1 0)
    · have hes : es2 x = none := by
        unfold es2
        rw [h0, h1]
        rfl
      refine ⟨?_, fun h => by rw [hes] at h; cases h⟩
      simp only [↓reduceIte, Bool.false_eq_true]
      cases h2 : dec_digit (x.getD 1 0)
      · have hex : ex x = none := by
          unfold ex r1
          simp only [getD_drop, Nat.add_zero, h0, h1, h2, ↓reduceIte, Bool.false_eq_true, Option.map_none]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold ej
        rw [hex, jq_of_eP x h0, shift_zero, List.drop_zero]
      · simp only [↓reduceIte]
        rw [groups_eq _ _ imaginary_under, imaginary_eq, shift_shift, shift_shift, List.drop_drop,
          List.drop_drop]
        have hex : ex x = some (Model.run dec_digit (x.drop 1) + jq ((x.drop 1).drop (Model.run dec_digit (x.drop 1))) + 1) := by
          unfold ex r1
          simp only [getD_drop, Nat.add_zero, h0, h1, h2, ↓reduceIte, Bool.false_eq_true, Option.map_some]
        unfold ej
        rw [hex]
        simp only [List.drop_drop]
        apply shift_end_congr <;> scalar_tac
    · have h2 : dec_digit (x.getD 2 0) = true := by
        cases h2 : dec_digit (x.getD 2 0)
        · exact absurd ⟨h0, h1, h2⟩ h
        · rfl
      have hex : ex x = some (Model.run dec_digit (x.drop 2) + jq ((x.drop 2).drop (Model.run dec_digit (x.drop 2))) + 2) := by
        unfold ex r1
        simp only [getD_drop, Nat.add_zero, h0, h1, h2, ↓reduceIte, Option.map_some]
      have hr := run_pos dec_digit (x.drop 2) rfl (by rw [getD_drop]; exact h2)
      refine ⟨?_, fun _ => ?_⟩
      · simp only [↓reduceIte, h2]
        rw [groups_eq _ _ imaginary_under, imaginary_eq, shift_shift, shift_shift, List.drop_drop,
          List.drop_drop]
        unfold ej
        rw [hex]
        simp only [List.drop_drop]
        apply shift_end_congr <;> scalar_tac
      · unfold ej
        rw [hex]
        scalar_tac

def refusal_to (n : Nat) : Option Nat → Except Nat Nat
  | some k => .error k
  | none => .ok n

def spec_w (w : List Nat) : Except Nat Nat :=
  match number_as_read.longest w with
  | none => .error 0
  | some n => refusal_to n (number_refusal w n)

theorem tail_eq0 (w : List Nat) (n : Nat) :
    refusal_to n ([none, none, underscore_between_digits w n, none, end_of_number w n].findSome? id) =
      shift n (end_m (w.drop n)) := by
  have hg : w[n]? = (w.drop n).head? := by simp [List.head?_drop]
  simp only [underscore_between_digits, end_of_number, List.findSome?, id]
  rw [hg]
  cases h : w.drop n with
  | nil => simp [refusal_to, end_m, keyword_after_number, ascii_name_character, between, is, shift]
  | cons c y =>
    by_cases h95 : c = 95
    · subst h95
      rw [end_m_under]
      simp [refusal_to, is, shift]
    · have hu : is '_' c = false := by simpa [is] using h95
      simp only [List.head?_cons, Option.any_some, hu, Bool.false_eq_true, ↓reduceIte, end_m,
        List.getD_cons_zero]
      rcases Bool.eq_false_or_eq_true (ascii_name_character c) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (keyword_after_number (c :: y)) with hk | hk <;>
        simp [ha, hk, shift, refusal_to]

theorem tail_eq (w : List Nat) (n : Nat) (l : Option Nat) (hl : l = none ∨ is '_' (w.getD n 0) = true) :
    refusal_to n ([none, none, underscore_between_digits w n, l, end_of_number w n].findSome? id) =
      shift n (end_m (w.drop n)) := by
  by_cases h95 : is '_' (w.getD n 0) = true
  · have hx : w.drop n = 95 :: w.drop (n + 1) :=
      drop_cons_of_getD w n 95 (by simpa [is] using h95) (by decide)
    have hg : w[n]? = some 95 := by
      have : w[n]? = (w.drop n).head? := by simp [List.head?_drop]
      rw [this, hx]
      rfl
    have hu : underscore_between_digits w n = some n := by
      unfold underscore_between_digits
      rw [hg]
      rfl
    simp only [hu, List.findSome?, id]
    rw [hx, end_m_under]
    rfl
  · have hl' : l = none := hl.resolve_right h95
    subst hl'
    exact tail_eq0 w n

theorem base_none_of (w : List Nat) (h : ¬ (w.getD 0 0 = 48 ∧ letterP (w.getD 1 0) = true)) :
    base_prefix.longest w = none := by
  rw [longest_base_prefix, basePrefixLen]
  simp only [h, ↓reduceIte]

theorem key (w : List Nat) (a : Nat)
    (hN : number_as_read.longest w = some (a + ej (w.drop a)))
    (hB : base_prefix.longest w = none)
    (hE : exponent_sign.longest w = (es2 (w.drop a)).map (a + ·))
    (hL : ¬ expSpecial (w.drop a) → leading_zeros w (a + ej (w.drop a)) = none ∨
      is '_' (w.getD (a + ej (w.drop a)) 0) = true) :
    spec_w w = shift a (exponent_m (w.drop a)) := by
  unfold spec_w
  rw [hN]
  have hb : ∀ n, committed base_prefix w n = none := by
    intro n
    unfold committed
    rw [hB]
  by_cases hs : expSpecial (w.drop a)
  · have hc : committed exponent_sign w (a + ej (w.drop a)) = some (a + 2) := by
      unfold committed
      rw [hE, es2_special _ hs, ej_special _ hs]
      simp
    simp only [number_refusal, hb, hc, List.findSome?, id]
    rw [exponent_special _ hs]
    rfl
  · obtain ⟨hm, hlt⟩ := exponent_normal _ hs
    have hc : committed exponent_sign w (a + ej (w.drop a)) = none := by
      unfold committed
      rw [hE]
      cases h2 : es2 (w.drop a) with
      | none => rfl
      | some k =>
        have hk : k = 2 := by
          simp only [es2] at h2
          split at h2 <;> simp_all
        subst hk
        have := hlt h2
        simp only [Option.map_some]
        split
        · scalar_tac
        · rfl
    simp only [number_refusal, hb, hc]
    rw [tail_eq w _ _ (hL hs), hm, shift_shift, List.drop_drop]

end Proofs.Lexical.NumberCanon
