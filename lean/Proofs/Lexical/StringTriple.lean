import Proofs.Lexical.StringScan
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.string

open parser Proofs.Lexical.Strings Spec.Lexical Proofs.Lexical.Re

private theorem plain_span_eq (source : Slice U8) (quote : U8) (bytes : Bool) (start stop qa : Nat)
    (hq : quote.val = 39 ∨ quote.val = 34) (hle : start ≤ stop) (hstop : stop ≤ source.length)
    (hs : PlainSpan source quote start stop) :
    res bytes (long_body quote.val) start qa ((specSrc source).drop start) =
      res bytes (long_body quote.val) stop qa ((specSrc source).drop stop) := by
  rcases Nat.eq_or_lt_of_le hle with he | hlt
  · rw [he]
  have hi : start < source.val.length := by scalar_tac
  have hb := hs start hi (Nat.le_refl _) hlt
  rw [byte_getD source start hi] at hb
  obtain ⟨hl, hnq, h92, h13⟩ := hb
  have hp : start < (specSrc source).length := by
    simp only [specSrc, List.length_map]
    exact hi
  have hadv := skip_adv bytes quote.val _ (long_body_spec quote.val hq) (specSrc source) start qa
    hp hnq (fun _ => long_newline quote.val hq) (fun _ => long_cr quote.val hq)
  simp only [skip, cend, h92, h13, hl, false_and, ↓reduceIte, Adv] at hadv
  exact hadv.2.2.trans (plain_span_eq source quote bytes (start + 1) stop qa hq hlt hstop
    (fun i hi hlow hhigh => hs i hi (by scalar_tac) hhigh))
termination_by stop - start
decreasing_by scalar_decr_tac

theorem scan_triple_loop_eq (source : Slice U8) (quote_at : Usize) (kind : Literal) (quote : U8)
    (pos window : Usize) (hq : quote.val = 39 ∨ quote.val = 34) :
    scan_triple_loop source quote_at kind quote pos window ⦃ x => specEnd x =
      res (bytes_of kind) (long_body quote.val) pos.val quote_at.val
        ((specSrc source).drop pos.val) ⦄ := by
  have hB := long_body_spec quote.val hq
  have hq0 : quote.val ≠ 0 := by rcases hq with h | h <;> rw [h] <;> decide
  unfold scan_triple_loop unterminated
  dsimp only
  split
  next hlt =>
    have hlt' : pos.val < source.length := by scalar_tac
    step with triple_block_spec source pos quote window hlt' as ⟨next, plain, hb⟩
    split
    · obtain ⟨hg, hstop, hs⟩ := hb ‹plain = true›
      apply WP.spec_mono (scan_triple_loop_eq source quote_at kind quote next next hq)
      intro x hx
      exact hx.trans (plain_span_eq source quote (bytes_of kind) pos.val next.val quote_at.val
        hq (Nat.le_of_lt hg) hstop hs).symm
    have hlen : pos.val < (specSrc source).length := by
      simp only [specSrc, List.length_map]
      scalar_tac
    step as ⟨byte, hbyte⟩
    have hb : byte.val = (specSrc source).getD pos.val 0 := by
      rw [hbyte]
      exact byte_getD source pos.val (by scalar_tac)
    split
    · rename_i heq
      have hbq : (specSrc source).getD pos.val 0 = quote.val := by rw [← hb, heq]
      step as ⟨i2, hi2⟩
      step with lexer.name.byte_at_getD as ⟨i3, hi3⟩
      split
      · rename_i heq3
        have hbq1 : (specSrc source).getD (pos.val + 1) 0 = quote.val := by rw [← hi2, ← hi3, heq3]
        have hp1 : pos.val + 1 < source.length :=
          lexer.name.lt_of_getD source _ (by rw [hbq1]; exact Nat.pos_of_ne_zero hq0)
        step as ⟨i4, hi4⟩
        step with lexer.name.byte_at_getD as ⟨i5, hi5⟩
        split
        · rename_i heq5
          have hbq2 : (specSrc source).getD (pos.val + 2) 0 = quote.val := by
            rw [← hi4, ← hi5, heq5]
          have hp2 : pos.val + 2 < (specSrc source).length :=
            lt_of_getD_ne _ _ (by rw [hbq2]; exact hq0)
          have hp2' : pos.val + 2 < source.length := by
            simp only [specSrc, List.length_map] at hp2
            scalar_tac
          step as ⟨i6, hi6⟩
          simp only [specEnd]
          rw [triple_close (bytes_of kind) quote.val hq (specSrc source) pos.val quote_at.val hp2 hbq
            hbq1 hbq2]
          exact ok_eq (by scalar_tac)
        · rename_i hne5
          have hadv := tq_adv (bytes_of kind) quote.val hq (specSrc source) pos.val quote_at.val hlen
            hbq (fun h => hne5 (by
              have e : i5.val = quote.val := by rw [hi5, hi4]; exact h.2
              scalar_tac))
          step with skip_character_eq source pos quote_at kind hlt as ⟨x, hx⟩
          rw [← hx] at hadv
          step as ⟨cf, hcf⟩
          rcases x with v | err
          · simp only [specEnd, Adv] at hadv
            obtain ⟨g1, g2, g3⟩ := hadv
            cases cf with
            | Continue val =>
              simp only [unbranch, core.result.Result.Ok.injEq] at hcf
              subst hcf
              apply WP.spec_mono (scan_triple_loop_eq source quote_at kind quote v next hq)
              intro r hr
              rw [hr, g3]
            | Break e =>
              cases e with
              | Ok x => exact nomatch x
              | Err e => simp [unbranch] at hcf
          · simp only [specEnd, Adv] at hadv
            cases cf with
            | Continue val => simp [unbranch] at hcf
            | Break e =>
              cases e with
              | Ok x => exact nomatch x
              | Err e =>
                simp only [unbranch, core.result.Result.Err.injEq] at hcf
                subst hcf
                simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, specEnd] using hadv
      · rename_i hne3
        have hadv := tq_adv (bytes_of kind) quote.val hq (specSrc source) pos.val quote_at.val hlen
          hbq (fun h => hne3 (by
            have e : i3.val = quote.val := by rw [hi3, hi2]; exact h.1
            scalar_tac))
        step with skip_character_eq source pos quote_at kind hlt as ⟨x, hx⟩
        rw [← hx] at hadv
        step as ⟨cf, hcf⟩
        rcases x with v | err
        · simp only [specEnd, Adv] at hadv
          obtain ⟨g1, g2, g3⟩ := hadv
          cases cf with
          | Continue val =>
            simp only [unbranch, core.result.Result.Ok.injEq] at hcf
            subst hcf
            apply WP.spec_mono (scan_triple_loop_eq source quote_at kind quote v next hq)
            intro r hr
            rw [hr, g3]
          | Break e =>
            cases e with
            | Ok x => exact nomatch x
            | Err e => simp [unbranch] at hcf
        · simp only [specEnd, Adv] at hadv
          cases cf with
          | Continue val => simp [unbranch] at hcf
          | Break e =>
            cases e with
            | Ok x => exact nomatch x
            | Err e =>
              simp only [unbranch, core.result.Result.Err.injEq] at hcf
              subst hcf
              simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, specEnd] using hadv
    · rename_i hne
      have hbq : (specSrc source).getD pos.val 0 ≠ quote.val := by
        rw [← hb]
        intro h
        apply hne
        scalar_tac
      have hadv := skip_adv (bytes_of kind) quote.val _ hB (specSrc source) pos.val quote_at.val
        hlen hbq (fun _ => long_newline quote.val hq) (fun _ => long_cr quote.val hq)
      step with skip_character_eq source pos quote_at kind hlt as ⟨x, hx⟩
      rw [← hx] at hadv
      step as ⟨cf, hcf⟩
      rcases x with v | err
      · simp only [specEnd, Adv] at hadv
        obtain ⟨g1, g2, g3⟩ := hadv
        cases cf with
        | Continue val =>
          simp only [unbranch, core.result.Result.Ok.injEq] at hcf
          subst hcf
          apply WP.spec_mono (scan_triple_loop_eq source quote_at kind quote v next hq)
          intro r hr
          rw [hr, g3]
        | Break e =>
          cases e with
          | Ok x => exact nomatch x
          | Err e => simp [unbranch] at hcf
      · simp only [specEnd, Adv] at hadv
        cases cf with
        | Continue val => simp [unbranch] at hcf
        | Break e =>
          cases e with
          | Ok x => exact nomatch x
          | Err e =>
            simp only [unbranch, core.result.Result.Err.injEq] at hcf
            subst hcf
            simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, specEnd] using hadv
  next hge =>
    have hnil : (specSrc source).drop pos.val = [] :=
      lexer.name.specSrc_drop_end source pos.val (by scalar_tac)
    step*
    simp only [specEnd, specErr]
    rw [hnil, res_none _ _ _ _ _ (nil_dead _ hB.not_nullable)]
termination_by source.length - pos.val
decreasing_by all_goals scalar_decr_tac

theorem scan_single_eq (source : Slice U8) (quote_at : Usize) (kind : Literal) (q : Nat)
    (hqv : (specSrc source).getD quote_at.val 0 = q) (hq : q = 39 ∨ q = 34) :
    scan_single source quote_at kind ⦃ x => specEnd x =
      res (bytes_of kind) (short_body q) (quote_at.val + 1) quote_at.val
        ((specSrc source).drop (quote_at.val + 1)) ⦄ := by
  have hlt : quote_at.val < source.length :=
    lexer.name.lt_of_getD source _ (by rw [hqv]; rcases hq with h | h <;> rw [h] <;> decide)
  unfold scan_single
  step as ⟨quote, hquote⟩
  have hv : quote.val = q := by
    rw [hquote, byte_getD source quote_at.val (by scalar_tac), hqv]
  step as ⟨pos, hpos⟩
  apply WP.spec_mono (scan_single_loop_eq source quote_at kind quote pos (hv ▸ hq))
  intro x hx
  rw [hx, hv, hpos]

theorem scan_triple_eq (source : Slice U8) (quote_at : Usize) (kind : Literal) (q : Nat)
    (hqv : (specSrc source).getD quote_at.val 0 = q) (hq : q = 39 ∨ q = 34)
    (h2 : quote_at.val + 2 < source.length) :
    scan_triple source quote_at kind ⦃ x => specEnd x =
      res (bytes_of kind) (long_body q) (quote_at.val + 3) quote_at.val
        ((specSrc source).drop (quote_at.val + 3)) ⦄ := by
  unfold scan_triple
  step as ⟨quote, hquote⟩
  have hv : quote.val = q := by
    rw [hquote, byte_getD source quote_at.val (by scalar_tac), hqv]
  step as ⟨pos, hpos⟩
  apply WP.spec_mono (scan_triple_loop_eq source quote_at kind quote pos pos (hv ▸ hq))
  intro x hx
  rw [hx, hv, hpos]

end seedbed_python.lexer.string
