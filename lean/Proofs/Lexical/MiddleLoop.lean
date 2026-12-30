import Proofs.Lexical.MiddleStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.interpolated_string

open Proofs.Lexical.Middles Proofs.Lexical.Strings parser

theorem skip_text_character_eq (source : Slice U8) (pos : Usize) (c : Context)
    (m : Spec.Lexical.Middle) (named : Bool) (hm : middleOf c = some m) (hq : QuoteOk m)
    (hp : pos.val < source.length)
    (hqp : (Spec.Lexical.f_quote m.string).isPrefixOf ((specSrc source).drop pos.val) = false)
    (ho : Spec.Lexical.opens_field m ((specSrc source).drop pos.val) = false)
    (hc : (!named && Spec.Lexical.closes_field m ((specSrc source).drop pos.val)) = false) :
    skip_text_character source pos c named ⦃ Step m (specSrc source) pos.val named ⦄ := by
  obtain ⟨hms, _, hdb, htx, hfi⟩ := middle_facts c m hm
  have htr : m.string.quote.triple = c.triple := by rw [hms]; rfl
  have hop : m.string.opening = c.opening.val := by rw [hms]; rfl
  have hslen : pos.val < (specSrc source).length := by
    simp only [specSrc, List.length_map]
    scalar_tac
  rw [Spec.Lexical.opens_field, starts_open, starts_open2, getD_of_drop, getD_of_drop,
    Nat.add_zero] at ho
  rw [Spec.Lexical.closes_field, starts_close, getD_of_drop, Nat.add_zero] at hc
  unfold skip_text_character
  step as ⟨byte, hbyte⟩
  have hb : byte.val = (specSrc source).getD pos.val 0 := by
    rw [hbyte]
    exact lexer.string.byte_getD source pos.val (by scalar_tac)
  split
  · rename_i h125
    have e125 : (specSrc source).getD pos.val 0 = 125 := by rw [← hb, h125]; rfl
    split
    · rename_i hn
      step as ⟨i, hi⟩
      simp only [Step]
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      rw [hi, show named = true by simpa using hn]
      exact named_close_scan m _ _ hslen e125
    · rename_i hn
      have hnf : named = false := by simpa using hn
      subst hnf
      have hif : m.in_field = false := by
        rw [e125] at hc
        simpa using hc
      have hff : m.in_format_spec = false := by
        cases h : m.in_format_spec
        · rfl
        · rw [hfi h] at hif
          cases hif
      have hdb' : doubles_braces c = ok true := by rw [hdb, hff]; rfl
      split
      · rename_i h123
        exact absurd (h125.symm.trans h123) (by decide)
      · exact doubled_step source pos c m false hdb' hp (by rw [e125]; decide)
          (fun e => close_doubled_scan m hq hif _ _
            (lt_of_getD_ne _ _ (by rw [e, e125]; decide)) e125 (by rw [e, e125]))
          (fun n => lone_close_scan m hq hif _ _ hslen e125 (by rw [e125] at n; exact n))
  · rename_i h125
    have n125 : (specSrc source).getD pos.val 0 ≠ 125 := byte_ne byte _ 125#u8 hb h125
    split
    · rename_i h123
      have e123 : (specSrc source).getD pos.val 0 = 123 := by rw [← hb, h123]; rfl
      rw [e123] at ho
      have h1 : ((specSrc source).getD (pos.val + 1) 0 == 123) = true ∧ m.in_format_spec = false := by
        revert ho
        cases ((specSrc source).getD (pos.val + 1) 0 == 123) <;> cases m.in_format_spec <;> simp
      have he1 : (specSrc source).getD (pos.val + 1) 0 = 123 := beq_iff_eq.1 h1.1
      have hdb' : doubles_braces c = ok true := by rw [hdb, h1.2]; rfl
      exact doubled_step source pos c m named hdb' hp (by rw [e123]; decide)
        (fun _ => open_doubled_scan m hq h1.2 _ _ named
          (lt_of_getD_ne _ _ (by rw [he1]; decide)) e123 he1)
        (fun n => absurd (he1.trans e123.symm) n)
    · rename_i h123
      have n123 : (specSrc source).getD pos.val 0 ≠ 123 := byte_ne byte _ 123#u8 hb h123
      split
      · rename_i h92
        have e92 : (specSrc source).getD pos.val 0 = 92 := by rw [← hb, h92]; rfl
        exact skip_escape_eq source pos c m named hm hq hp e92
      · rename_i h92
        have n92 : (specSrc source).getD pos.val 0 ≠ 92 := byte_ne byte _ 92#u8 hb h92
        step with cursor.is_line_end_val as ⟨le, hle⟩
        split
        · rename_i hl
          have hlv : (specSrc source).getD pos.val 0 = 10 ∨ (specSrc source).getD pos.val 0 = 13 := by
            rcases hle.1 hl with h | h
            · left
              rw [← hb, h]
              rfl
            · right
              rw [← hb, h]
              rfl
          split
          · rename_i htrip
            exact cend_step source pos named m pos.val pos.val (Nat.le_refl _) hp
              (newline_cadv m hq (by rw [htr]; exact htrip) _ _ named hslen hlv)
          · rename_i htrip
            unfold line_end_error unterminated
            rw [htx]
            have hl1 := line_single_scan m hq (by rw [htr]; simpa using htrip) _ _ named hslen hlv
            cases hif : m.in_field
            · simp only [Bool.not_false, ↓reduceIte, bind_ok, WP.spec_ok, Step, specErr]
              rw [hl1, hif, hop]
              rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok, Step,
                specErr]
              rw [hl1, hif]
              rfl
        · rename_i hl
          have n10 : (specSrc source).getD pos.val 0 ≠ 10 := fun h =>
            hl (hle.2 (Or.inl (UScalar.eq_of_val_eq (by rw [hb, h]; rfl))))
          have n13 : (specSrc source).getD pos.val 0 ≠ 13 := fun h =>
            hl (hle.2 (Or.inr (UScalar.eq_of_val_eq (by rw [hb, h]; rfl))))
          exact cend_step source pos named m pos.val pos.val (Nat.le_refl _) hp
            (plain_cadv m hq _ _ named hslen n92 n10 n13 n123 n125 hqp)

theorem stops_spec (m : Spec.Lexical.Middle) (hq : QuoteOk m) (named : Bool) (w : List Nat)
    (h : ((Spec.Lexical.f_quote m.string).isPrefixOf w || Spec.Lexical.opens_field m w ||
      (!named && Spec.Lexical.closes_field m w)) = true) :
    Spec.Lexical.ends_middle m w = true ∧ (named && Spec.Lexical.starts "}" w) = false := by
  refine ⟨?_, ?_⟩
  · unfold Spec.Lexical.ends_middle
    revert h
    cases (Spec.Lexical.f_quote m.string).isPrefixOf w <;> cases Spec.Lexical.opens_field m w <;>
      cases Spec.Lexical.closes_field m w <;> cases named <;> simp
  · cases named
    · rfl
    · cases hs : Spec.Lexical.starts "}" w
      · rfl
      · exfalso
        rw [starts_close] at hs
        have h0 : w.getD 0 0 = 125 := beq_iff_eq.1 hs
        have e1 : (Spec.Lexical.f_quote m.string).isPrefixOf w = false := by
          rw [quote_prefix _ (quote_ne_zero m hq), h0]
          rcases hq with e | e <;> rw [e] <;> rfl
        have e2 : Spec.Lexical.opens_field m w = false := by
          rw [Spec.Lexical.opens_field, starts_open, h0]
          rfl
        rw [e1, e2] at h
        simp at h

theorem scan_text_loop_eq (source : Slice U8) (c : Context) (m : Spec.Lexical.Middle)
    (hm : middleOf c = some m) (hq : QuoteOk m) (pos : Usize) (named : Bool) :
    scan_text_loop source c pos named ⦃ r =>
      specEnd r = Proofs.Lexical.Middles.scan m (specSrc source) pos.val named ⦄ := by
  have hop : m.string.opening = c.opening.val := by rw [(middle_facts c m hm).1]; rfl
  unfold scan_text_loop unterminated
  dsimp only
  split
  · rename_i hlt
    step with text_stops_eq source pos c m named hm hq as ⟨b, hb⟩
    split
    · rename_i hbt
      obtain ⟨he, hn⟩ := stops_spec m hq named _ (by rw [← hb]; exact hbt)
      simp only [WP.spec_ok, specEnd]
      rw [stop_scan m _ _ named he hn]
    · rename_i hbf
      have hf : ((Spec.Lexical.f_quote m.string).isPrefixOf ((specSrc source).drop pos.val) ||
          Spec.Lexical.opens_field m ((specSrc source).drop pos.val) ||
          (!named && Spec.Lexical.closes_field m ((specSrc source).drop pos.val))) = false := by
        rw [← hb]
        simpa using hbf
      rcases Bool.or_eq_false_iff.1 hf with ⟨h12, hc⟩
      rcases Bool.or_eq_false_iff.1 h12 with ⟨hqp, ho⟩
      step with skip_text_character_eq source pos c m named hm hq hlt hqp ho hc as ⟨r, hr⟩
      step as ⟨cf, hcf⟩
      cases r with
      | Ok v =>
        obtain ⟨e, named'⟩ := v
        simp only [Step] at hr
        obtain ⟨h1, h2, h3⟩ := hr
        have h2' : e.val ≤ source.length := by
          simp only [specSrc, List.length_map] at h2
          scalar_tac
        cases cf with
        | Continue val =>
          simp only [unbranch, core.result.Result.Ok.injEq] at hcf
          subst hcf
          dsimp only
          apply WP.spec_mono (scan_text_loop_eq source c m hm hq e named')
          intro r hr'
          rw [hr', h3]
        | Break x =>
          cases x with
          | Ok y => exact nomatch y
          | Err x => simp [unbranch] at hcf
      | Err x =>
        simp only [Step] at hr
        cases cf with
        | Continue val => simp [unbranch] at hcf
        | Break x' =>
          cases x' with
          | Ok y => exact nomatch y
          | Err x' =>
            simp only [unbranch, core.result.Result.Err.injEq] at hcf
            subst hcf
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, specEnd, hr]
  · rename_i hge
    simp only [bind_ok, WP.spec_ok, specEnd, specErr]
    rw [end_scan m hq _ _ named (by simp only [specSrc, List.length_map]; scalar_tac), hop]
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem scan_text_eq (source : Slice U8) (start : Usize) (c : Context) (m : Spec.Lexical.Middle)
    (hm : middleOf c = some m) (hq : c.quote.val = 39 ∨ c.quote.val = 34) :
    scan_text source start c ⦃ r =>
      specEnd r = (Spec.Lexical.middle_token m (specSrc source) start.val).map Spec.Tok.stop ⦄ := by
  have hq' : QuoteOk m := by
    have hqc : m.string.quote.char = c.quote.val := by rw [(middle_facts c m hm).1]; rfl
    unfold QuoteOk
    rw [hqc]
    exact hq
  rw [middle_token_stop]
  exact scan_text_loop_eq source c m hm hq' start false

end seedbed_python.lexer.interpolated_string
