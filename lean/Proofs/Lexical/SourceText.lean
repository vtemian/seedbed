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

theorem check_text_loop_eq (source : Slice U8) (pos : Usize) (hp : pos.val ≤ source.length) :
    encoding.check_text_loop source pos ⦃ r => TextFrom source pos.val r ⦄ := by
  unfold encoding.check_text_loop
  dsimp only
  split
  next hlt =>
    have hd := name.specSrc_drop source pos.val hlt
    unfold encoding.text_character_end
    step as ⟨byte, hbyte⟩
    have hd' : (specSrc source).drop pos.val = byte.val :: (specSrc source).drop (pos.val + 1) := by
      rw [hd, hbyte]
    split
    next h0 =>
      step as ⟨cf, hcf⟩
      rw [cf_of_err _ cf hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, TextFrom, specCheck, specErr]
      rw [hd', lsc_decode _ 0 1 (by rw [h0]; exact decode_ascii 0 _ (by decide))]
      simp [shiftErr]
    next h0 =>
      have hb0 : byte.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      split
      next hlow =>
        step as ⟨e, he⟩
        step as ⟨cf, hcf⟩
        rw [cf_of_ok _ cf hcf]
        apply WP.spec_mono (check_text_loop_eq source e (by scalar_tac))
        intro r hr
        simp only [TextFrom] at hr ⊢
        rw [hr, hd', lsc_decode _ byte.val 1 (decode_ascii _ _ (by scalar_tac))]
        simp only [hb0, ↓reduceIte, List.drop_succ_cons, List.drop_zero, Option.map_map]
        rw [he]
        congr 1
        funext x
        simp only [Function.comp_apply, shiftErr_add]
      next hlow =>
        have hpl : pos.val < source.val.length := by scalar_tac
        have hhigh : 0x80 ≤ (source.val[pos.val]!).val := by
          rw [show source.val[pos.val]! = byte by rw [hbyte]; exact getElem!_pos source.val pos.val hpl]
          scalar_tac
        step with name.decode_spec_eq source pos hlt hhigh as ⟨o, ho⟩
        rw [hd'] at ho
        rcases o with _ | ⟨c, width⟩
        · step as ⟨cf, hcf⟩
          rw [cf_of_err _ cf hcf]
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, TextFrom, specCheck, specErr]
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
          apply WP.spec_mono (check_text_loop_eq source e (by scalar_tac))
          intro r hr
          simp only [TextFrom] at hr ⊢
          rw [hr, hd', lsc_decode _ c.val width.val hdec]
          simp only [hc, ↓reduceIte, Option.map_map]
          rw [← hd', List.drop_drop, he]
          congr 1
          funext x
          simp only [Function.comp_apply, shiftErr_add]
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
