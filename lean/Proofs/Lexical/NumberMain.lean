import Proofs.Lexical.NumberPaths

namespace Proofs.Lexical.NumberCanon

open Spec.Lexical Re Model

theorem dec_path (c : Nat) (v : List Nat) (hd : dec_digit c = true)
    (hB : base_prefix.longest (c :: v) = none) (hP : Pref.longest (c :: v) = none) :
    spec_w (c :: v) = decimal_m (c :: v) := by
  have hr : Model.run dec_digit (c :: v) = Model.run dec_digit v + 1 := by
    cases v <;> simp [Model.run, hd]
  have hN := nar_dec (c :: v) hd hP
  have hE := es_dec (c :: v) hd
  obtain ⟨hs1, hs2⟩ := run_stop dec_digit rfl rfl (c :: v)
  have hdp := dp_take c v hd
  have hdm : decimal_m (c :: v) =
      if is '_' ((c :: v).getD (Model.run dec_digit v + 1) 0) then .error (Model.run dec_digit v + 1)
      else if (!float_tail ((c :: v).getD (Model.run dec_digit v + 1) 0) && is '0' ((c :: v).getD 0 0) &&
          !((c :: v).take (Model.run dec_digit v + 1)).all zero_or_underscore) = true then .error 0
      else if is '.' ((c :: v).getD (Model.run dec_digit v + 1) 0) then
        shift (Model.run dec_digit v + 1 + 1) (fraction_m ((c :: v).drop (Model.run dec_digit v + 1 + 1)))
      else shift (Model.run dec_digit v + 1) (exponent_m ((c :: v).drop (Model.run dec_digit v + 1))) := rfl
  rw [hdm]
  rw [hr] at hN hE hs1 hs2
  have hc0 : ((c :: v).take (Model.run dec_digit v + 1)).getD 0 0 = c := rfl
  generalize Model.run dec_digit v + 1 = e at hN hE hs1 hs2 hdp hc0 ⊢
  rw [getD_drop0] at hs1 hs2
  by_cases hu : is '_' ((c :: v).getD e 0) = true
  · simp only [hu, ↓reduceIte]
    have h95 : (c :: v).getD e 0 = 95 := by simpa [is] using hu
    have hx : (c :: v).drop e = 95 :: (c :: v).drop (e + 1) := drop_cons_of_getD _ _ _ h95 (by decide)
    have hej : ej ((c :: v).drop e) = 0 := ej_zero _ (by rw [hx]; rfl) (by rw [hx]; rfl)
    have htl : tl ((c :: v).drop e) = ej ((c :: v).drop e) := tl_nodot _ (by rw [hx]; rfl)
    rw [key (c :: v) e (by rw [hN, htl]) hB (by rw [hE, longest_EST_nodot _ (by rw [hx]; rfl)])
      (fun _ => Or.inr (by rw [hej, Nat.add_zero]; exact hu)), hx, exponent_under]
    rfl
  have hu' : is '_' ((c :: v).getD e 0) = false := by simpa using hu
  simp only [hu', Bool.false_eq_true, ↓reduceIte]
  by_cases hf : float_tail ((c :: v).getD e 0) = true
  · simp only [hf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hdot : is '.' ((c :: v).getD e 0) = true
    · simp only [hdot, ↓reduceIte]
      have h46 : (c :: v).getD e 0 = 46 := by simpa [is] using hdot
      have hx : (c :: v).drop e = 46 :: (c :: v).drop (e + 1) := drop_cons_of_getD _ _ _ h46 (by decide)
      have htl : tl ((c :: v).drop e) = frac ((c :: v).drop (e + 1)) + 1 := by
        rw [hx]
        rfl
      have hE1 : exponent_sign.longest (c :: v) =
          (((alt ESe (seq digitpart ESe)).longest ((c :: v).drop (e + 1))).map (· + 1)).map (e + ·) := by
        rw [hE, hx, longest_EST_dot]
      by_cases hy : dec_digit (((c :: v).drop (e + 1)).getD 0 0) = true
      · have hfm : fraction_m ((c :: v).drop (e + 1)) =
            shift (Model.run dec_digit ((c :: v).drop (e + 1)))
              (exponent_m (((c :: v).drop (e + 1)).drop (Model.run dec_digit ((c :: v).drop (e + 1))))) := by
          unfold fraction_m
          simp only [hy, ↓reduceIte]
          exact groups_eq dec_digit exponent_m exponent_under _
        generalize hrr : Model.run dec_digit ((c :: v).drop (e + 1)) = r at hfm
        have hda : ((c :: v).drop (e + 1)).drop r = (c :: v).drop (e + 1 + r) := dd2 _ _ _ _ rfl
        have hN1 : number_as_read.longest (c :: v) = some ((e + 1 + r) + ej ((c :: v).drop (e + 1 + r))) := by
          rw [hN, htl, frac_dig _ hy, hrr, hda]
          congr 1
          scalar_tac
        have hE2 : exponent_sign.longest (c :: v) =
            (es2 ((c :: v).drop (e + 1 + r))).map ((e + 1 + r) + ·) := by
          rw [hE1, longest_ES2, ite_eq_left_of_eq_true _ _ (eq_true hy), hrr, hda]
          cases es2 ((c :: v).drop (e + 1 + r)) with
          | none => rfl
          | some k => exact congrArg some (by scalar_tac)
        have hL : leading_zeros (c :: v) ((e + 1 + r) + ej ((c :: v).drop (e + 1 + r))) = none :=
          lz_none_le _ _ e hN1 (by scalar_tac) hf
        rw [key (c :: v) (e + 1 + r) hN1 hB hE2 (fun _ => Or.inl hL), hfm, shift_shift, hda]
      · have hy' : dec_digit (((c :: v).drop (e + 1)).getD 0 0) = false := by simpa using hy
        have hfm : fraction_m ((c :: v).drop (e + 1)) = exponent_m ((c :: v).drop (e + 1)) := by
          unfold fraction_m
          simp only [hy', Bool.false_eq_true, ↓reduceIte]
        have hN1 : number_as_read.longest (c :: v) = some ((e + 1) + ej ((c :: v).drop (e + 1))) := by
          rw [hN, htl, frac_nodig _ hy']
          congr 1
          scalar_tac
        have hE2 : exponent_sign.longest (c :: v) = (es2 ((c :: v).drop (e + 1))).map ((e + 1) + ·) := by
          rw [hE1, longest_ES2]
          simp only [hy', Bool.false_eq_true, ↓reduceIte]
          cases es2 ((c :: v).drop (e + 1)) with
          | none => rfl
          | some k => exact congrArg some (by scalar_tac)
        have hL : leading_zeros (c :: v) ((e + 1) + ej ((c :: v).drop (e + 1))) = none :=
          lz_none_le _ _ e hN1 (by scalar_tac) hf
        rw [key (c :: v) (e + 1) hN1 hB hE2 (fun _ => Or.inl hL), hfm]
    · have hdot' : is '.' ((c :: v).getD e 0) = false := by simpa using hdot
      simp only [hdot', Bool.false_eq_true, ↓reduceIte]
      have hdotP : dotP (((c :: v).drop e).getD 0 0) = false := by
        rw [getD_drop0]
        simpa [is, dotP] using hdot
      have hN0 : number_as_read.longest (c :: v) = some (e + ej ((c :: v).drop e)) := by
        rw [hN, tl_nodot _ hdotP]
      have hE0 : exponent_sign.longest (c :: v) = (es2 ((c :: v).drop e)).map (e + ·) := by
        rw [hE, longest_EST_nodot _ hdotP]
      have hL : leading_zeros (c :: v) (e + ej ((c :: v).drop e)) = none :=
        lz_none_le _ _ e hN0 (by scalar_tac) hf
      rw [key (c :: v) e hN0 hB hE0 (fun _ => Or.inl hL)]
  · have hf' : float_tail ((c :: v).getD e 0) = false := by simpa using hf
    obtain ⟨heP, hjP, hdP⟩ := ft_false _ hf'
    have heP' : eP (((c :: v).drop e).getD 0 0) = false := by rw [getD_drop0]; exact heP
    have hjP' : jP (((c :: v).drop e).getD 0 0) = false := by rw [getD_drop0]; exact hjP
    have hdP' : dotP (((c :: v).drop e).getD 0 0) = false := by rw [getD_drop0]; exact hdP
    have hej : ej ((c :: v).drop e) = 0 := ej_zero _ heP' hjP'
    have hes : es2 ((c :: v).drop e) = none := by
      unfold es2
      rw [heP']
      rfl
    have hall : ∀ x ∈ (c :: v).take e, good x := all_dp _ ((mem_den _ _).2 hdp)
    simp only [hf', Bool.not_false, Bool.true_and]
    by_cases hz : (is '0' ((c :: v).getD 0 0) && !((c :: v).take e).all zero_or_underscore) = true
    · simp only [hz, ↓reduceIte]
      rw [Bool.and_eq_true] at hz
      have hz1 : is '0' ((c :: v).getD 0 0) = true := hz.1
      have hz2 : ((c :: v).take e).all zero_or_underscore = false := by
        simpa using hz.2
      have hc48 : c = 48 := by simpa [is] using hz1
      have hnz : ∃ x ∈ (c :: v).take e, ¬ zp x := by
        by_contra hcon
        have hT : ((c :: v).take e).all zero_or_underscore = true := by
          rw [List.all_eq_true]
          intro x hx
          have hzx : zp x := by
            by_contra h'
            exact hcon ⟨x, hx, h'⟩
          rcases hzx with rfl | rfl <;> rfl
        rw [hT] at hz2
        cases hz2
      have hNum : NUMBER.accepts ((c :: v).take e) = false :=
        lz_not_number _ hall (by rw [hc0, hc48]) hnz
      have hN0 : number_as_read.longest (c :: v) = some e := by
        rw [hN, tl_nodot _ hdP', hej, Nat.add_zero]
      have hcb : committed base_prefix (c :: v) e = none := by
        unfold committed
        rw [hB]
      have hce : committed exponent_sign (c :: v) e = none := by
        unfold committed
        rw [hE, longest_EST_nodot _ hdP', hes, Option.map_none]
      have hub : underscore_between_digits (c :: v) e = none := by
        rw [ubd_eq, hu']
        rfl
      have hl : leading_zeros (c :: v) e = some 0 := by
        rw [lz_eq, hNum, hf']
        rfl
      unfold spec_w
      rw [hN0]
      show refusal_to e (number_refusal (c :: v) e) = .error 0
      unfold number_refusal
      rw [hcb, hce, hub, hl]
      rfl
    · have hz' : (is '0' ((c :: v).getD 0 0) && !((c :: v).take e).all zero_or_underscore) = false := by
        simpa using hz
      have hdot' : is '.' ((c :: v).getD e 0) = false := by
        simpa [is, dotP] using hdP
      simp only [hz', hdot', Bool.false_eq_true, ↓reduceIte]
      have hacc : NUMBER.accepts ((c :: v).take e) = true := by
        by_cases h48 : c = 48
        · have hT : ((c :: v).take e).all zero_or_underscore = true := by
            have h1 : is '0' ((c :: v).getD 0 0) = true := by
              show is '0' c = true
              rw [h48]
              rfl
            rw [h1] at hz'
            simpa using hz'
          refine zero_number _ hdp (fun x hx => ?_)
          have := List.all_eq_true.1 hT x hx
          simp [zero_or_underscore, is] at this
          exact this
        · exact dec_number _ hdp (by rw [hc0]; exact h48)
      have hN0 : number_as_read.longest (c :: v) = some (e + ej ((c :: v).drop e)) := by
        rw [hN, tl_nodot _ hdP']
      have hE0 : exponent_sign.longest (c :: v) = (es2 ((c :: v).drop e)).map (e + ·) := by
        rw [hE, longest_EST_nodot _ hdP']
      have hL : leading_zeros (c :: v) (e + ej ((c :: v).drop e)) = none := by
        rw [hej, Nat.add_zero, lz_eq, hacc, hf']
        rfl
      rw [key (c :: v) e hN0 hB hE0 (fun _ => Or.inl hL)]

theorem dot_path (v : List Nat) (hd : dec_digit (v.getD 0 0) = true) :
    spec_w (46 :: v) = number_m (46 :: v) := by
  have hm : number_m (46 :: v) = shift 1 (fraction_m v) := rfl
  have hfm : fraction_m v = shift (Model.run dec_digit v) (exponent_m (v.drop (Model.run dec_digit v))) := by
    unfold fraction_m
    simp only [hd, ↓reduceIte]
    exact groups_eq dec_digit exponent_m exponent_under v
  have hda : (46 :: v).drop (1 + Model.run dec_digit v) = v.drop (Model.run dec_digit v) :=
    (dd2 (46 :: v) 1 (Model.run dec_digit v) _ rfl).symm
  have hN : number_as_read.longest (46 :: v) =
      some ((1 + Model.run dec_digit v) + ej ((46 :: v).drop (1 + Model.run dec_digit v))) := by
    rw [nar_dot v hd, hda]
    congr 1
    scalar_tac
  have hB : base_prefix.longest (46 :: v) = none := base_none_of _ (fun h => absurd h.1 (by simp))
  have hE : exponent_sign.longest (46 :: v) =
      (es2 ((46 :: v).drop (1 + Model.run dec_digit v))).map ((1 + Model.run dec_digit v) + ·) := by
    rw [es_dot v hd, hda]
    cases es2 (v.drop (Model.run dec_digit v)) with
    | none => rfl
    | some k => exact congrArg some (by scalar_tac)
  have hL : leading_zeros (46 :: v)
      ((1 + Model.run dec_digit v) + ej ((46 :: v).drop (1 + Model.run dec_digit v))) = none :=
    lz_none_le _ _ 0 hN (by scalar_tac) rfl
  rw [key (46 :: v) _ hN hB hE (fun _ => Or.inl hL), hm, hfm, shift_shift, hda]

end Proofs.Lexical.NumberCanon
