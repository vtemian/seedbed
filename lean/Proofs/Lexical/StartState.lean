import Proofs.Lexical.DeclarationCheck
import Proofs.TokenCapacity
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv stack_inv_empty)

theorem bom_getD (s : List Nat) : byte_order_mark.isPrefixOf s =
    (0xEF == s.getD 0 0 && 0xBB == s.getD 1 0 && 0xBF == s.getD 2 0) := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp [byte_order_mark, List.isPrefixOf_cons_cons, Bool.and_assoc]

theorem has_bom_eq (source : Slice U8) :
    encoding.has_byte_order_mark source ⦃ b => b = byte_order_mark.isPrefixOf (specSrc source) ⦄ := by
  rw [bom_getD]
  unfold encoding.has_byte_order_mark
  repeat' (first | (step with name.byte_at_getD as ⟨x, hx⟩) | split)
  all_goals (try simp only [WP.spec_ok])
  all_goals (apply Bool.eq_iff_iff.2; simp_all [u8_eq_iff])

theorem text_start_bom (s : List Nat) (h : byte_order_mark.isPrefixOf s = true) :
    text_start s = 3 := by
  unfold text_start
  simp only [h, ↓reduceIte]
  rfl

theorem text_start_none (s : List Nat) (h : byte_order_mark.isPrefixOf s = false) :
    text_start s = 0 := by
  simp [text_start, h]

theorem start_steps (st : Lexer compact) (s : List Nat) (hpos : st.pos.val = text_start s)
    (hd : st.depth.val = 0) (hcl : st.context_levels.val = 0) (hl : st.levels.val = 0)
    (hi : colOf st.indent = Column.zero) (hals : st.at_line_start = true)
    (hlt : st.line_has_token = false)
    (htok : specPacked st.tokens =
      if 0 < text_start s then [⟨.ByteOrderMark, 0, text_start s⟩] else []) :
    Steps (.Ok st) (.ok (start s)) := by
  have hst := stack_inv_empty st hd hcl
  have hind : indentsOf st = [Column.zero] := by
    simp [indentsOf, hl, hi]
  refine ⟨?_, hst.1, ?_, ?_, ?_⟩
  · unfold abs start
    rw [hst.2, hind, hpos, hals, hlt, htok]
  · rw [hl]
    exact Nat.zero_le _
  · rw [hind]
    rfl
  · rw [hind]
    intro c hc
    cases hc

theorem start_state_eq (compact : Bool) (source : Slice U8) :
    start_state compact source ⦃ r => Steps r (match encodings (specSrc source) with
      | some e => .error e
      | none => .ok (start (specSrc source))) ⦄ := by
  have hw : encoding.BYTE_ORDER_MARK_WIDTH.val = 3 := by simp [encoding.BYTE_ORDER_MARK_WIDTH]
  have hc : colOf { tab_to_eight := 0#usize, tab_as_one := 0#usize } = Column.zero := rfl
  unfold start_state empty_state indentation.zero_column
  simp only [Std.bind_assoc, Std.bind_ok]
  step with token_capacity_spec
  simp only [packed.empty_eq, Std.bind_ok]
  step with has_bom_eq as ⟨b, hb⟩
  split
  next hbt =>
    have hts := text_start_bom _ (hb ▸ hbt)
    step with check_declaration_eq source encoding.BYTE_ORDER_MARK_WIDTH true
      (by rw [hts, hw]) (by rw [hts]; rfl) as ⟨r, hr⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue x =>
      have hr' : r = .Ok x := hcf
      rw [hr'] at hr
      simp only [specCheck] at hr
      rw [← hr]
      unfold push
      step with packed.push_value packed.emptyTokens _ compact packed.empty_room as ⟨v, hv⟩
      apply start_steps _ _ (by rw [hts, hw]) rfl rfl rfl hc rfl rfl
      simp [specPacked, hv, hts, hw, specTok]
    | Break e =>
      cases e with
      | Ok x => exact nomatch x
      | Err e =>
        have hr' : r = .Err e := hcf
        rw [hr'] at hr
        simp only [specCheck] at hr
        rw [← hr]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok]
        rfl
  next hbf =>
    have hts := text_start_none _ (by rw [← hb]; simpa using hbf)
    step with check_declaration_eq source 0#usize false (by rw [hts]; rfl) (by rw [hts]; rfl)
      as ⟨r, hr⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue x =>
      have hr' : r = .Ok x := hcf
      rw [hr'] at hr
      simp only [specCheck] at hr
      rw [← hr]
      simp only [WP.spec_ok]
      apply start_steps _ _ (by rw [hts]; rfl) rfl rfl rfl hc rfl rfl
      simp [specPacked, hts]
    | Break e =>
      cases e with
      | Ok x => exact nomatch x
      | Err e =>
        have hr' : r = .Err e := hcf
        rw [hr'] at hr
        simp only [specCheck] at hr
        rw [← hr]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok]
        rfl

end Proofs.Lexical.Lines
