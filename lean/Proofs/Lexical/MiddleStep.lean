import Proofs.Lexical.MiddleLex
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Middles

def OnPair (P : core.result.Result (Usize × Bool) seedbed_python.error.LexError → Prop) (named : Bool) :
    core.result.Result Usize seedbed_python.error.LexError → Prop
  | .Ok v => P (.Ok (v, named))
  | .Err e => P (.Err e)

end Proofs.Lexical.Middles

namespace seedbed_python.lexer.interpolated_string

open Proofs.Lexical.Middles Proofs.Lexical.Strings parser

theorem bind_branch (x : Result (core.result.Result Usize error.LexError)) (named : Bool)
    (P : core.result.Result (Usize × Bool) error.LexError → Prop)
    (h : x ⦃ OnPair P named ⦄) :
    (do
      let r ← x
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, named))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Std.Usize × Bool) (core.convert.FromSame error.LexError) residual) ⦃ P ⦄ := by
  step with h as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  simp only [OnPair] at hr
  cases r with
  | Ok v =>
    cases cf with
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only [WP.spec_ok]
      exact hr
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
  | Err e =>
    cases cf with
    | Continue val => simp [unbranch] at hcf
    | Break e' =>
      cases e' with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch, core.result.Result.Err.injEq] at hcf
        subst hcf
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using hr

theorem step_of_cadv (m : Spec.Lexical.Middle) (s : List Nat) (lo p : Nat) (named : Bool)
    (hlo : p ≤ lo) (x : core.result.Result Usize error.LexError) (h : CAdv m s lo p named (specEnd x)) :
    OnPair (Step m s p named) named x := by
  simp only [OnPair]
  cases x with
  | Ok v =>
    simp only [specEnd, CAdv] at h
    simp only [Step]
    exact ⟨by scalar_tac, h.2.1, h.2.2⟩
  | Err e =>
    simp only [specEnd, CAdv] at h
    simp only [Step]
    exact h

theorem cend_step (source : Slice U8) (q : Usize) (named : Bool) (m : Spec.Lexical.Middle)
    (lo p : Nat) (hlo : p ≤ lo) (hq : q.val < source.length)
    (h : CAdv m (specSrc source) lo p named (cend false (specSrc source) q.val)) :
    (do
      let r ← lexer.string.character_end source q lexer.string.Literal.Text
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, named))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Std.Usize × Bool) (core.convert.FromSame error.LexError) residual)
      ⦃ Step m (specSrc source) p named ⦄ :=
  bind_branch _ named _ (WP.spec_mono (lexer.string.character_end_eq source q _ hq)
    (fun x hx => step_of_cadv m _ lo p named hlo x (by rw [hx]; exact h)))

theorem doubled_step (source : Slice U8) (pos : Usize) (c : Context) (m : Spec.Lexical.Middle)
    (named : Bool) (hdb : doubles_braces c = ok true) (hp : pos.val < source.length)
    (hnz : (specSrc source).getD pos.val 0 ≠ 0)
    (hok : (specSrc source).getD (pos.val + 1) 0 = (specSrc source).getD pos.val 0 →
      Proofs.Lexical.Middles.scan m (specSrc source) pos.val named =
        Proofs.Lexical.Middles.scan m (specSrc source) (pos.val + 2) false)
    (herr : (specSrc source).getD (pos.val + 1) 0 ≠ (specSrc source).getD pos.val 0 →
      Proofs.Lexical.Middles.scan m (specSrc source) pos.val named = .error (.UnexpectedByte pos.val)) :
    (do
      let r ← skip_doubled_brace source pos c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, false))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Std.Usize × Bool) (core.convert.FromSame error.LexError) residual)
      ⦃ Step m (specSrc source) pos.val named ⦄ := by
  apply bind_branch
  unfold skip_doubled_brace
  rw [hdb]
  simp only [↓reduceIte, bind_ok]
  step as ⟨i, hi⟩
  step with lexer.name.byte_at_getD as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hv2 : i2.val = (specSrc source).getD pos.val 0 := by
    rw [hi2]
    exact lexer.string.byte_getD source pos.val (by scalar_tac)
  split
  · rename_i heq
    have e : (specSrc source).getD (pos.val + 1) 0 = (specSrc source).getD pos.val 0 := by
      rw [← hi, ← hi1, heq, hv2]
    have hlt1 : pos.val + 1 < source.length :=
      lexer.name.lt_of_getD source _ (by rw [e]; scalar_tac)
    step as ⟨i3, hi3⟩
    simp only [OnPair, Step]
    refine ⟨by scalar_tac, by simp only [specSrc, List.length_map]; scalar_tac, ?_⟩
    rw [hi3]
    exact hok e
  · rename_i hne
    have n : (specSrc source).getD (pos.val + 1) 0 ≠ (specSrc source).getD pos.val 0 := by
      rw [← hi, ← hi1, ← hv2]
      intro h
      exact hne (UScalar.eq_of_val_eq h)
    simp only [WP.spec_ok, OnPair, Step, specErr]
    exact herr n

theorem skip_escape_eq (source : Slice U8) (pos : Usize) (c : Context) (m : Spec.Lexical.Middle)
    (named : Bool) (hm : middleOf c = some m) (hq : QuoteOk m) (hp : pos.val < source.length)
    (h92 : (specSrc source).getD pos.val 0 = 92) :
    skip_escape source pos c named ⦃ Step m (specSrc source) pos.val named ⦄ := by
  obtain ⟨hms, _, _, _, _⟩ := middle_facts c m hm
  have hop : m.string.opening = c.opening.val := by rw [hms]; rfl
  have hraw : m.string.raw = c.raw := by rw [hms]; rfl
  unfold skip_escape unterminated
  step as ⟨next, hnext⟩
  split
  · rename_i hend
    have hl : (specSrc source).length ≤ pos.val + 1 := by
      simp only [specSrc, List.length_map]
      scalar_tac
    have hslen : pos.val < (specSrc source).length := by
      simp only [specSrc, List.length_map]
      scalar_tac
    simp only [WP.spec_ok, Step, specErr]
    rw [esc_end_scan m hq _ _ named hslen hl h92, hop]
  · rename_i hend
    have hp1 : pos.val + 1 < (specSrc source).length := by
      simp only [specSrc, List.length_map]
      scalar_tac
    step as ⟨escaped, hesc⟩
    have hev : escaped.val = (specSrc source).getD (pos.val + 1) 0 := by
      rw [hesc, ← hnext]
      exact lexer.string.byte_getD source _ (by scalar_tac)
    split
    · rename_i h123
      have e : (specSrc source).getD (pos.val + 1) 0 = 123 := by rw [← hev, h123]; rfl
      simp only [WP.spec_ok, Step]
      refine ⟨by scalar_tac, by simp only [specSrc, List.length_map] at hp1 ⊢; scalar_tac, ?_⟩
      rw [hnext]
      exact esc_brace_scan m hq _ _ named hp1 h92 (Or.inl e)
    · rename_i h123
      have n123 := byte_ne escaped _ 123#u8 hev h123
      split
      · rename_i h125
        have e : (specSrc source).getD (pos.val + 1) 0 = 125 := by rw [← hev, h125]; rfl
        simp only [WP.spec_ok, Step]
        refine ⟨by scalar_tac, by simp only [specSrc, List.length_map] at hp1 ⊢; scalar_tac, ?_⟩
        rw [hnext]
        exact esc_brace_scan m hq _ _ named hp1 h92 (Or.inr e)
      · rename_i h125
        have n125 := byte_ne escaped _ 125#u8 hev h125
        split
        · rename_i hr
          exact cend_step source next named m (pos.val + 1) pos.val (by scalar_tac) (by scalar_tac)
            (by
              rw [hnext]
              exact esc_cadv m hq _ _ named hp1 h92 n123 n125
                (fun h => by rw [hraw, hr] at h; exact absurd h.1 (by decide)))
        · rename_i hr
          split
          · rename_i h78
            have e78 : (specSrc source).getD (pos.val + 1) 0 = 78 := by rw [← hev, h78]; rfl
            step as ⟨i1, hi1⟩
            step with lexer.name.byte_at_getD as ⟨i2, hi2⟩
            split
            · rename_i hb
              have e2 : (specSrc source).getD (pos.val + 2) 0 = 123 := by
                rw [show pos.val + 2 = i1.val by scalar_tac, ← hi2, hb]
                rfl
              have hlt2 : pos.val + 2 < source.length :=
                lexer.name.lt_of_getD source _ (by rw [e2]; decide)
              step as ⟨i3, hi3⟩
              simp only [Step]
              refine ⟨by scalar_tac, by simp only [specSrc, List.length_map]; scalar_tac, ?_⟩
              rw [show i3.val = pos.val + 3 by scalar_tac]
              have hr' : m.string.raw = false := by rw [hraw]; simpa using hr
              exact esc_named_scan m hq hr' _ _ named
                (by simp only [specSrc, List.length_map]; scalar_tac) h92 e78 e2
            · rename_i hb
              have n2 : (specSrc source).getD (pos.val + 2) 0 ≠ 123 := by
                rw [show pos.val + 2 = i1.val by scalar_tac]
                exact byte_ne i2 _ 123#u8 hi2 hb
              exact cend_step source next named m (pos.val + 1) pos.val (by scalar_tac) (by scalar_tac)
                (by
                  rw [hnext]
                  exact esc_cadv m hq _ _ named hp1 h92 n123 n125 (fun h => n2 h.2.2))
          · rename_i h78
            have n78 := byte_ne escaped _ 78#u8 hev h78
            exact cend_step source next named m (pos.val + 1) pos.val (by scalar_tac) (by scalar_tac)
              (by
                rw [hnext]
                exact esc_cadv m hq _ _ named hp1 h92 n123 n125 (fun h => n78 h.2.1))

end seedbed_python.lexer.interpolated_string
