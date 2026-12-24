import Proofs.Lexical.LineMap
import Proofs.Lexical.Names
import Proofs.Encoding
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.parser

theorem shiftErr_add (a b : Nat) (e : LexError) : shiftErr a (shiftErr b e) = shiftErr (a + b) e := by
  cases e <;> simp only [shiftErr, LexError.UnexpectedByte.injEq, LexError.NullByte.injEq] <;>
    scalar_tac

theorem shiftErr_zero (e : LexError) : shiftErr 0 e = e := by
  cases e <;> simp [shiftErr]

theorem lsc_nil : lexical_source_character [] = none := by
  simp [lexical_source_character, characters, characters.go, not_utf8]

theorem lsc_decode (w : List Nat) (c n : Nat) (h : decode w = some (c, n)) :
    lexical_source_character w =
      if c = 0 then some (.NullByte 0)
      else (lexical_source_character (w.drop n)).map (shiftErr n) := by
  obtain ⟨_, _, hn⟩ := decode_width w c n h
  have hl : w.length = n + (w.drop n).length := by rw [List.length_drop]; scalar_tac
  unfold lexical_source_character not_utf8
  rw [characters_of_decode w c n h, hl]
  generalize characters (w.drop n) = rest
  by_cases hc : c = 0
  · simp [List.findIdx?_cons, source_character, hc]
  · have hc' : (c != 0) = true := by simp [hc]
    cases hk : rest.findIdx? (fun c => !(c.1 != 0)) with
    | some k => simp [List.findIdx?_cons, source_character, hc', hc, hk, shiftErr]
    | none =>
      by_cases hw : (List.map Prod.snd rest).sum < w.length - n
      · simp [List.findIdx?_cons, source_character, hc', hc, hk, hw, shiftErr]
      · simp [List.findIdx?_cons, source_character, hc', hc, hk, hw]

theorem lsc_none (w : List Nat) (h : decode w = none) (hne : w ≠ []) :
    lexical_source_character w = some (.UnexpectedByte 0) := by
  have hl : 0 < w.length := List.length_pos_iff.2 hne
  unfold lexical_source_character not_utf8
  rw [characters_of_decode_none w h]
  simp [hl]

def TextFrom (source : Slice U8) (pos : Nat) (r : core.result.Result Unit error.LexError) : Prop :=
  specCheck r = (lexical_source_character ((specSrc source).drop pos)).map (shiftErr pos)

theorem decode_lead_nonzero (w : List Nat) (b : Nat) (c n : Nat) (hb : 0x80 ≤ b)
    (h : decode (b :: w) = some (c, n)) : c ≠ 0 := by
  intro hc
  subst hc
  obtain ⟨_, hp⟩ := decode_sound (b :: w) 0 n h
  have hu : utf8 0 = [0] := by decide
  rw [hu] at hp
  obtain ⟨t, ht⟩ := hp
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
  scalar_tac

private theorem textFrom_decode {source : Slice U8} {start c width : Nat}
    (hdec : decode ((specSrc source).drop start) = some (c, width)) (hc : c ≠ 0)
    {r : core.result.Result Unit error.LexError} (ht : TextFrom source (start + width) r) :
    TextFrom source start r := by
  simp only [TextFrom] at ht ⊢
  rw [ht, lsc_decode _ c width hdec]
  simp only [hc, ↓reduceIte, List.drop_drop, Option.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, shiftErr_add]

private theorem textFrom_ascii (source : Slice U8) (start stop : Nat)
    (h : stop ≤ source.length) (hle : start ≤ stop) (ha : encoding.AsciiSpan source start stop)
    (r : core.result.Result Unit error.LexError) (hr : TextFrom source stop r) :
    TextFrom source start r := by
  rcases Nat.eq_or_lt_of_le hle with he | hlt
  · rw [he]; exact hr
  have hs : start < source.length := Nat.lt_of_lt_of_le hlt h
  obtain ⟨lo, high⟩ := ha start (by scalar_tac) (Nat.le_refl _) hlt
  have ht := textFrom_ascii source (start + 1) stop h hlt
    (fun i hi hl hu => ha i hi (by scalar_tac) hu) r hr
  exact textFrom_decode (width := 1)
    (by rw [name.specSrc_drop source start hs]; exact decode_ascii _ _ high) lo ht
termination_by stop - start
decreasing_by scalar_decr_tac

private def WindowFrom (source : Slice U8) (start minimum : Nat) :
    core.result.Result Usize error.LexError → Prop
  | .Ok e => minimum ≤ e.val ∧ e.val ≤ source.length ∧
      ∀ r, TextFrom source e.val r → TextFrom source start r
  | .Err err => TextFrom source start (.Err err)

private theorem window_decode {source : Slice U8} {start minimum c width : Nat}
    (hdec : decode ((specSrc source).drop start) = some (c, width)) (hc : c ≠ 0)
    (r : core.result.Result Usize error.LexError)
    (hr : WindowFrom source (start + width) minimum r) : WindowFrom source start minimum r := by
  cases r with
  | Ok e => exact ⟨hr.1, hr.2.1, fun result ht => textFrom_decode hdec hc (hr.2.2 result ht)⟩
  | Err err => exact textFrom_decode hdec hc hr

private theorem check_window_loop_eq (source : Slice U8) (stop pos : Usize) (minimum : Nat)
    (hmin : minimum ≤ stop.val) (hs : stop.val ≤ source.length) (hp : pos.val ≤ source.length) :
    encoding.check_window_loop source stop pos ⦃ r => WindowFrom source pos.val minimum r ⦄ := by
  unfold encoding.check_window_loop
  split
  next hlt =>
    have hsrc : pos.val < source.length := by scalar_tac
    have hd := name.specSrc_drop source pos.val hsrc
    unfold encoding.text_character_end
    step as ⟨byte, hbyte⟩
    have hd' : (specSrc source).drop pos.val = byte.val :: (specSrc source).drop (pos.val + 1) := by
      rw [hd, hbyte]
    split
    next h0 =>
      step as ⟨cf, hcf⟩
      rw [cf_of_err _ cf hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WindowFrom, TextFrom, specCheck, specErr]
      rw [hd', lsc_decode _ 0 1 (by rw [h0]; exact decode_ascii 0 _ (by decide))]
      simp [shiftErr]
    next h0 =>
      have hb0 : byte.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      split
      next hlow =>
        step as ⟨e, he⟩
        step as ⟨cf, hcf⟩
        rw [cf_of_ok _ cf hcf]
        apply WP.spec_mono (check_window_loop_eq source stop e minimum hmin hs (by scalar_tac))
        intro r hr
        rw [he] at hr
        exact window_decode (c := byte.val) (by rw [hd']; exact decode_ascii _ _ (by scalar_tac)) hb0 r hr
      next hlow =>
        have hpl : pos.val < source.val.length := by scalar_tac
        have hhigh : 0x80 ≤ (source.val[pos.val]!).val := by
          rw [show source.val[pos.val]! = byte by rw [hbyte]; exact getElem!_pos source.val pos.val hpl]
          scalar_tac
        step with name.decode_spec_eq source pos hsrc hhigh as ⟨o, ho⟩
        rw [hd'] at ho
        rcases o with _ | ⟨c, width⟩
        · step as ⟨cf, hcf⟩
          rw [cf_of_err _ cf hcf]
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, WindowFrom, TextFrom, specCheck, specErr]
          rw [hd', lsc_none _ ho.symm (List.cons_ne_nil _ _)]
          simp [shiftErr]
        · have hdec := ho.symm
          simp only [Option.map_some] at hdec
          have hc := decode_lead_nonzero _ byte.val c.val width.val (by scalar_tac) hdec
          obtain ⟨_, _, hwl⟩ := decode_width _ _ _ hdec
          have hlen : (List.drop (pos.val + 1) (specSrc source)).length = source.length - (pos.val + 1) := by
            simp [specSrc]
          simp only [List.length_cons, hlen] at hwl
          have hsum : pos.val + width.val ≤ source.length := by scalar_tac
          step as ⟨e, he⟩
          step as ⟨cf, hcf⟩
          rw [cf_of_ok _ cf hcf]
          apply WP.spec_mono (check_window_loop_eq source stop e minimum hmin hs (by scalar_tac))
          intro r hr
          rw [he] at hr
          exact window_decode (c := c.val) (by rw [hd']; exact hdec) hc r hr
  next =>
    simp only [WP.spec_ok]
    exact ⟨by scalar_tac, hp, fun _ h => h⟩
termination_by source.length - pos.val
decreasing_by all_goals scalar_decr_tac

private theorem check_window_eq (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    encoding.check_window source start ⦃ r => WindowFrom source start.val (start.val + 1) r ⦄ := by
  unfold encoding.check_window
  step as ⟨remaining, hr⟩
  step with encoding.window_stop_spec source start remaining h hr as ⟨stop, hlt, hle⟩
  exact check_window_loop_eq source stop start (start.val + 1) hlt hle (Nat.le_of_lt h)

theorem check_text_loop_eq (source : Slice U8) (pos : Usize) (hp : pos.val ≤ source.length) :
    encoding.check_text_loop source pos ⦃ r => TextFrom source pos.val r ⦄ := by
  unfold encoding.check_text_loop
  dsimp only
  split
  next hlt =>
    step with encoding.ascii_block_spec source pos hp as ⟨b, hb⟩
    split
    · rename_i ht
      obtain ⟨hw, ha⟩ := hb.mp ht
      simp only [encoding.ASCII_BLOCK_WIDTH]
      step as ⟨e, he⟩
      apply WP.spec_mono (check_text_loop_eq source e (by scalar_tac))
      intro r hr
      rw [he] at hr
      exact textFrom_ascii source pos.val (pos.val + 32) hw (by scalar_tac) ha r hr
    step with check_window_eq source pos hlt as ⟨window, hw⟩
    cases window with
    | Ok e =>
      obtain ⟨hnext, he, hshift⟩ := hw
      step as ⟨cf, hcf⟩
      rw [cf_of_ok _ cf hcf]
      exact WP.spec_mono (check_text_loop_eq source e he) hshift
    | Err err =>
      step as ⟨cf, hcf⟩
      rw [cf_of_err _ cf hcf]
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        WindowFrom] using hw
  next hge =>
    simp only [WP.spec_ok, TextFrom, specCheck]
    rw [name.specSrc_drop_end source pos.val (by scalar_tac), lsc_nil]
    rfl
termination_by source.length - pos.val
decreasing_by all_goals scalar_decr_tac

theorem check_text_eq (source : Slice U8) :
    encoding.check_text source ⦃ r => specCheck r = lexical_source_character (specSrc source) ⦄ := by
  apply WP.spec_mono (check_text_loop_eq source 0#usize (by scalar_tac))
  intro r hr
  have h0 : (0#usize : Usize).val = 0 := by simp
  simp only [TextFrom, h0, List.drop_zero] at hr
  rw [hr]
  cases lexical_source_character (specSrc source) <;> simp [shiftErr_zero]

end Proofs.Lexical.Lines
