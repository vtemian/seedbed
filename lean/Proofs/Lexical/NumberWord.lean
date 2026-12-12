import Proofs.Lexical.NumberMain

namespace Proofs.Lexical.NumberCanon

open Spec.Lexical Re Model

theorem letter_facts (l : Nat) (hl : letterP l = true) :
    dec_digit l = false ∧ is '_' l = false ∧ eP l = false ∧ jP l = false ∧ dotP l = false ∧ l ≠ 95 := by
  simp only [letterP, bP, oP, xP, Bool.or_eq_true, beq_iff_eq] at hl
  rcases hl with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> decide

theorem pref_path (l : Nat) (v : List Nat) (p : Nat → Bool) (hl : letterP l = true) (hp95 : p 95 = false)
    (hp0 : p 0 = false) (hPref : Pref.longest (48 :: l :: v) = (pre p v).map (· + 2)) :
    spec_w (48 :: l :: v) = shift 2 (prefixed_m p v) := by
  obtain ⟨hld, hlu, hle, hlj, hldot, hl95⟩ := letter_facts l hl
  have h0 : Model.run dec_digit (l :: v) = 0 := by cases v <;> simp [Model.run, hld, hlu]
  have hr1 : Model.run dec_digit (48 :: l :: v) = 1 := by
    have h1 : Model.run dec_digit (48 :: l :: v) = Model.run dec_digit (l :: v) + 1 := rfl
    rw [h1, h0]
  have hDec : Dec.longest (48 :: l :: v) = some 1 := by
    rw [longest_Dec, ite_eq_left_of_eq_true _ _ (eq_true (show dec_digit ((48 :: l :: v).getD 0 0) = true from rfl)),
      hr1, show (48 :: l :: v).drop 1 = l :: v from rfl, tl_nodot (l :: v) hldot, ej_zero (l :: v) hle hlj, Nat.add_zero]
  have hDot : Dot.longest (48 :: l :: v) = none := by
    rw [longest_Dot]
    split
    · next h => exact absurd h.1 (by simp [dotP])
    · rfl
  have hB : base_prefix.longest (48 :: l :: v) = some (if is '_' (v.getD 0 0) then 3 else 2) := by
    rw [longest_base_prefix, basePrefixLen]
    split
    · rfl
    · next h => exact absurd ⟨rfl, hl⟩ h
  have hE : exponent_sign.longest (48 :: l :: v) = none := by
    have hes : es2 (l :: v) = none := by
      unfold es2
      rw [show eP ((l :: v).getD 0 0) = false from hle]
      rfl
    rw [es_dec (48 :: l :: v) rfl, hr1, show (48 :: l :: v).drop 1 = l :: v from rfl, longest_EST_nodot (l :: v) hldot,
      hes, Option.map_none]
  have hce : ∀ n, committed exponent_sign (48 :: l :: v) n = none := by
    intro n
    unfold committed
    rw [hE]
  have hlbad : bad ((48 :: l :: v).getD 1 0) := bad_of l hld hl95
  have hgr : ∀ u, groups p u digit_or_end_m =
      shift (Model.run p u) (end_m (u.drop (Model.run p u))) := by
    intro u
    rw [groups_eq p digit_or_end_m (fun y => by rw [digit_or_end_eq, end_m_under]) u, digit_or_end_eq]
  by_cases hu : is '_' (v.getD 0 0) = true
  · have h95v : v.getD 0 0 = 95 := by simpa [is] using hu
    have hpv : p (v.getD 0 0) = false := by rw [h95v]; exact hp95
    have hpre : pre p v = if p (v.getD 1 0) then some (Model.run p (v.drop 1) + 1) else none := by
      simp only [pre, hpv, hu, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    have hpm : prefixed_m p v =
        if p (v.getD 1 0) then shift 1 (groups p (v.drop 1) digit_or_end_m) else .error 1 := by
      simp only [prefixed_m, hu, ↓reduceIte]
    rw [hpm]
    by_cases hp1 : p (v.getD 1 0) = true
    · simp only [hp1, ↓reduceIte] at hpre ⊢
      have hge : 1 ≤ Model.run p (v.drop 1) := run_pos p (v.drop 1) hp0 (by rw [getD_drop]; exact hp1)
      rw [hgr]
      generalize Model.run p (v.drop 1) = r at hpre hge ⊢
      have hN : number_as_read.longest (48 :: l :: v) = some (r + 1 + 2) := by
        rw [longest_of_den den_number_as_read, Canon, longest_alt, longest_alt, hDec, hDot, hPref, hpre]
        show some (max 1 (r + 1 + 2)) = some (r + 1 + 2)
        rw [Nat.max_eq_right (by scalar_tac)]
      have hcb : committed base_prefix (48 :: l :: v) (r + 1 + 2) = none := by
        unfold committed
        rw [hB]
        simp only [hu, ↓reduceIte]
        split
        · next h => exact absurd h (by scalar_tac)
        · rfl
      have hlz : leading_zeros (48 :: l :: v) (r + 1 + 2) = none := lz_none_bad _ _ 1 hN (by scalar_tac) hlbad
      have hd3 : (48 :: l :: v).drop (r + 1 + 2) = (v.drop 1).drop r := by
        rw [dd2 v 1 r (1 + r) rfl, Nat.add_comm r 1]
        rfl
      unfold spec_w
      rw [hN]
      show refusal_to (r + 1 + 2) (number_refusal (48 :: l :: v) (r + 1 + 2)) = _
      unfold number_refusal
      rw [hcb, hce, tail_eq _ _ _ (Or.inl hlz), shift_shift, shift_shift, hd3]
      congr 1
      scalar_tac
    · have hp1' : p (v.getD 1 0) = false := by simpa using hp1
      simp only [hp1', Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      have hN : number_as_read.longest (48 :: l :: v) = some 1 := by
        rw [longest_of_den den_number_as_read, Canon, longest_alt, longest_alt, hDec, hDot, hPref, hpre,
          Option.map_none]
      have hcb : committed base_prefix (48 :: l :: v) 1 = some 3 := by
        simp only [committed, hB, hu, ↓reduceIte]
        rfl
      unfold spec_w
      rw [hN]
      show refusal_to 1 (number_refusal (48 :: l :: v) 1) = _
      unfold number_refusal
      rw [hcb]
      rfl
  · have hu' : is '_' (v.getD 0 0) = false := by simpa using hu
    have hpre : pre p v = if p (v.getD 0 0) then some (Model.run p v) else none := by
      simp only [pre, hu', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hpm : prefixed_m p v = if p (v.getD 0 0) then groups p v digit_or_end_m else .error 0 := by
      simp only [prefixed_m, hu', Bool.false_eq_true, ↓reduceIte]
    rw [hpm]
    by_cases hp1 : p (v.getD 0 0) = true
    · simp only [hp1, ↓reduceIte] at hpre ⊢
      have hge : 1 ≤ Model.run p v := run_pos p v hp0 hp1
      rw [hgr]
      generalize Model.run p v = r at hpre hge ⊢
      have hN : number_as_read.longest (48 :: l :: v) = some (r + 2) := by
        rw [longest_of_den den_number_as_read, Canon, longest_alt, longest_alt, hDec, hDot, hPref, hpre]
        show some (max 1 (r + 2)) = some (r + 2)
        rw [Nat.max_eq_right (by scalar_tac)]
      have hcb : committed base_prefix (48 :: l :: v) (r + 2) = none := by
        unfold committed
        rw [hB]
        simp only [hu', Bool.false_eq_true, ↓reduceIte]
        split
        · next h => exact absurd h (by scalar_tac)
        · rfl
      have hlz : leading_zeros (48 :: l :: v) (r + 2) = none := lz_none_bad _ _ 1 hN (by scalar_tac) hlbad
      have hd2 : (48 :: l :: v).drop (r + 2) = v.drop r := rfl
      unfold spec_w
      rw [hN]
      show refusal_to (r + 2) (number_refusal (48 :: l :: v) (r + 2)) = _
      unfold number_refusal
      rw [hcb, hce, tail_eq _ _ _ (Or.inl hlz), shift_shift, hd2]
      congr 1
      scalar_tac
    · have hp1' : p (v.getD 0 0) = false := by simpa using hp1
      simp only [hp1', Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      have hN : number_as_read.longest (48 :: l :: v) = some 1 := by
        rw [longest_of_den den_number_as_read, Canon, longest_alt, longest_alt, hDec, hDot, hPref, hpre,
          Option.map_none]
      have hcb : committed base_prefix (48 :: l :: v) 1 = some 2 := by
        simp only [committed, hB, hu', Bool.false_eq_true, ↓reduceIte]
        rfl
      unfold spec_w
      rw [hN]
      show refusal_to 1 (number_refusal (48 :: l :: v) 1) = _
      unfold number_refusal
      rw [hcb]
      rfl

theorem radix_none (x : Nat) (h : letterP x = false) : radix_of x = none := by
  simp_all [radix_of, letterP, bP, oP, xP, is]

theorem spec_w_eq (w : List Nat)
    (hw : dec_digit (w.getD 0 0) = true ∨ (w.getD 0 0 = 46 ∧ dec_digit (w.getD 1 0) = true)) :
    spec_w w = number_m w := by
  cases w with
  | nil =>
    rcases hw with h | h
    · exact absurd h (by decide)
    · exact absurd h.1 (by decide)
  | cons c v =>
    rcases hw with hd | ⟨h46, hd⟩
    · have hd' : dec_digit c = true := hd
      by_cases hpre : c = 48 ∧ letterP (v.getD 0 0) = true
      · obtain ⟨rfl, hl⟩ := hpre
        cases v with
        | nil => exact absurd hl (by decide)
        | cons l u =>
          have hl' : letterP l = true := hl
          have hl2 := hl'
          simp only [letterP, bP, oP, xP, Bool.or_eq_true, beq_iff_eq] at hl2
          rcases hl2 with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
          · exact pref_path _ u bin_digit hl' rfl rfl (by rw [longest_Pref]; rfl)
          · exact pref_path _ u bin_digit hl' rfl rfl (by rw [longest_Pref]; rfl)
          · exact pref_path _ u oct_digit hl' rfl rfl (by rw [longest_Pref]; rfl)
          · exact pref_path _ u oct_digit hl' rfl rfl (by rw [longest_Pref]; rfl)
          · exact pref_path _ u hex_digit hl' rfl rfl (by rw [longest_Pref]; rfl)
          · exact pref_path _ u hex_digit hl' rfl rfl (by rw [longest_Pref]; rfl)
      · have hB : base_prefix.longest (c :: v) = none := base_none_of _ hpre
        have hP : Pref.longest (c :: v) = none := by
          rw [longest_Pref]
          split
          · next h =>
            have hlf : letterP ((c :: v).getD 1 0) = false := by
              cases hx : letterP ((c :: v).getD 1 0)
              · rfl
              · exact (hpre ⟨h, hx⟩).elim
            simp only [letterP, Bool.or_eq_false_iff] at hlf
            rw [hlf.1.1, hlf.1.2, hlf.2]
            rfl
          · rfl
        have hm : number_m (c :: v) = decimal_m (c :: v) := by
          unfold number_m
          have hdot : is '.' ((c :: v).getD 0 0) = false := (classes c (Or.inl hd')).2.2.1
          rw [hdot]
          split
          · next h => cases h
          · split
            · next h0 =>
              have hc : c = 48 := by simpa [is] using h0
              have hlf : letterP (v.getD 0 0) = false := by
                cases hx : letterP (v.getD 0 0)
                · rfl
                · exact (hpre ⟨hc, hx⟩).elim
              rw [show (c :: v).getD 1 0 = v.getD 0 0 from rfl, radix_none _ hlf]
            · rfl
        rw [hm]
        exact dec_path c v hd' hB hP
    · have hc : c = 46 := h46
      subst hc
      exact dot_path v hd

theorem numbers_spec (s : List Nat) (i : Nat) :
    (numbers s i).map Spec.Tok.stop = to_spec i (spec_w (s.drop i)) := by
  cases h : number_as_read.longest (s.drop i) with
  | none =>
    simp only [numbers, spec_w, h]
    rfl
  | some n =>
    simp only [numbers, spec_w, h]
    cases number_refusal (s.drop i) n <;> rfl

end Proofs.Lexical.NumberCanon
