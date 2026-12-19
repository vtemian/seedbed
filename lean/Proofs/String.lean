import Aeneas
import SeedbedPython.Funs
import Proofs.Cursor
import Proofs.Name
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.string

def After (source : Slice U8) (pos : Nat) (r : core.result.Result Usize error.LexError) : Prop :=
  ∀ e, r = .Ok e → pos < e.val ∧ e.val ≤ source.length

theorem after_err (source : Slice U8) (pos : Nat) (err : error.LexError) :
    After source pos (.Err err) := by
  intro e he
  cases he

theorem after_ok (source : Slice U8) (pos : Nat) (e : Usize) (h1 : pos < e.val)
    (h2 : e.val ≤ source.length) : After source pos (.Ok e) := by
  intro x hx
  cases hx
  exact ⟨h1, h2⟩

theorem after_mono (source : Slice U8) (pos low : Nat) (r : core.result.Result Usize error.LexError)
    (hl : low ≤ pos) (h : After source pos r) : After source low r := by
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  exact ⟨Nat.lt_of_le_of_lt hl h1, h2⟩

@[step]
theorem unterminated_spec (quote_at : Usize) :
    unterminated quote_at ⦃ _ => True ⦄ := by
  unfold unterminated
  simp

@[step]
theorem is_quote_spec (byte : U8) :
    is_quote byte ⦃ b => b = true → byte ≠ 0#u8 ⦄ := by
  unfold is_quote
  step*

@[step]
theorem prefix_letter_spec (byte : U8) :
    prefix_letter byte ⦃ _ => True ⦄ := by
  unfold prefix_letter
  repeat (first | split | simp)

@[step]
theorem literal_spec (p : U8) :
    literal p ⦃ _ => True ⦄ := by
  unfold literal
  repeat (first | split | simp)

@[step]
theorem scan_prefix_loop_spec (source : Slice U8) (pos : Usize) (seen : U8)
    (h : pos.val ≤ source.length) :
    scan_prefix_loop source pos seen ⦃ r => pos.val ≤ r.1.val ∧ r.1.val ≤ source.length ⦄ := by
  unfold scan_prefix_loop
  dsimp only
  split
  next =>
    step as ⟨b, hb⟩
    step
    split
    next =>
      simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h⟩
    next =>
      step*
  next =>
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_prefix_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    scan_prefix source start ⦃ r => start.val ≤ r.1.val ∧ r.1.val ≤ source.length ⦄ :=
  scan_prefix_loop_spec source start 0#u8 h

@[step]
theorem character_end_spec (source : Slice U8) (pos : Usize) (kind : Literal)
    (hp : pos.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    character_end source pos kind ⦃ r => After source pos.val r ⦄ := by
  unfold character_end
  step as ⟨byte, hbyte⟩
  split
  · step as ⟨i, hi⟩
    step with cursor.byte_at_val_spec as ⟨b, hb1, hb2⟩
    split
    · next h10 =>
      have h1 : i.val < source.length := by
        rcases Nat.lt_or_ge i.val source.length with g | g
        · exact g
        · rw [hb2 g] at h10
          exact absurd h10 (by decide)
      step as ⟨e, he⟩
      exact after_ok _ _ _ (by scalar_tac) (by scalar_tac)
    · split
      · simp only [WP.spec_ok]
        exact after_ok _ _ _ (by scalar_tac) (by scalar_tac)
      · cases kind
        · simp only []
          step as ⟨o, ho⟩
          cases o with
          | none => simp only [WP.spec_ok]; exact after_err _ _ _
          | some p =>
            obtain ⟨c, w⟩ := p
            obtain ⟨w1, w2⟩ := ho c w rfl
            have hw : pos.val + w.val ≤ Usize.max := by scalar_tac
            simp only []
            step as ⟨e, he⟩
            exact after_ok _ _ _ (by scalar_tac) (by scalar_tac)
        · simp only [WP.spec_ok]
          exact after_err _ _ _
  · split
    · step as ⟨e, he⟩
      exact after_ok _ _ _ (by scalar_tac) (by scalar_tac)
    · cases kind
      · simp only []
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]; exact after_err _ _ _
        | some p =>
          obtain ⟨c, w⟩ := p
          obtain ⟨w1, w2⟩ := ho c w rfl
          have hw : pos.val + w.val ≤ Usize.max := by scalar_tac
          simp only []
          step as ⟨e, he⟩
          exact after_ok _ _ _ (by scalar_tac) (by scalar_tac)
      · simp only [WP.spec_ok]
        exact after_err _ _ _

@[step]
theorem skip_character_spec (source : Slice U8) (pos quote_at : Usize) (kind : Literal)
    (hp : pos.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    skip_character source pos quote_at kind ⦃ r => After source pos.val r ⦄ := by
  unfold skip_character
  step as ⟨b, hb⟩
  split
  · exact character_end_spec source pos kind hp hs
  · step as ⟨n, hn⟩
    split
    · step*
      exact after_err _ _ _
    · apply WP.spec_mono (character_end_spec source n kind (by scalar_tac) hs)
      intro r hr
      exact after_mono _ _ _ r (by scalar_tac) hr

theorem scan_single_loop_spec (source : Slice U8) (quote_at : Usize) (kind : Literal)
    (quote : U8) (pos : Usize) (hs : source.length + 2 ≤ Usize.max) :
    scan_single_loop source quote_at kind quote pos ⦃ r => After source pos.val r ⦄ := by
  unfold scan_single_loop
  dsimp only
  split
  next hlt =>
    step as ⟨byte, hbyte⟩
    split
    · step as ⟨e, he⟩
      exact after_ok _ _ _ (by scalar_tac) (by scalar_tac)
    · step
      split
      · step*
        exact after_err _ _ _
      · step with skip_character_spec source pos quote_at kind hlt hs as ⟨r, hr⟩
        step as ⟨cf, hcf⟩
        rcases r with v | err
        · obtain ⟨v1, v2⟩ := hr v rfl
          subst hcf
          apply WP.spec_mono (scan_single_loop_spec source quote_at kind quote v hs)
          intro r hr2
          exact after_mono _ _ _ r (Nat.le_of_lt v1) hr2
        · subst hcf
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, After]
  next =>
    step*
    exact after_err _ _ _
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

def PlainSpan (source : Slice U8) (quote : U8) (start stop : Nat) : Prop :=
  ∀ i (hi : i < source.val.length), start ≤ i → i < stop →
    source.val[i].val < 128 ∧ source.val[i].val ≠ quote.val ∧
    source.val[i].val ≠ 92 ∧ source.val[i].val ≠ 13

private theorem plain_byte_spec (byte quote : U8) (plain : Bool) :
    (if byte ≥ 128#u8 then ok false else if byte = quote then ok false
      else if byte = 92#u8 then ok false else if byte = 13#u8 then ok false else ok plain)
      ⦃ r => r = true → plain = true ∧ byte.val < 128 ∧ byte.val ≠ quote.val ∧
        byte.val ≠ 92 ∧ byte.val ≠ 13 ⦄ := by
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  simp only [WP.spec_ok]
  intro hp
  exact ⟨hp, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

private theorem plain_block_loop_spec (source : Slice U8) (pos : Usize) (quote : U8)
    (plain : Bool) (i : Usize) (h : pos.val + 16 ≤ source.length) :
    plain_block_loop source pos quote plain i ⦃ b => b = true → plain = true ∧
      PlainSpan source quote (pos.val + i.val) (pos.val + 16) ⦄ := by
  unfold plain_block_loop
  split
  next hlt =>
    simp only [TRIPLE_BLOCK] at hlt
    step as ⟨j, hj⟩
    step as ⟨byte, hb⟩
    step with plain_byte_spec byte quote plain as ⟨v, hv⟩
    step as ⟨k, hk⟩
    step with plain_block_loop_spec source pos quote v k h as ⟨b, hr⟩
    obtain ⟨hv', tail⟩ := hr ‹b = true›
    obtain ⟨head, good⟩ := hv hv'
    refine ⟨head, fun p hp hle hlt' => ?_⟩
    by_cases heq : p = j.val
    · subst p
      rw [← hb]
      exact good
    · exact tail p hp (by scalar_tac) hlt'
  next hge =>
    simp only [TRIPLE_BLOCK] at hge
    simp only [WP.spec_ok]
    intro hv
    refine ⟨hv, fun j hj hle hlt => ?_⟩
    scalar_tac
termination_by TRIPLE_BLOCK.val - i.val
decreasing_by scalar_decr_tac

theorem triple_block_spec (source : Slice U8) (pos : Usize) (quote : U8) (window : Usize)
    (hp : pos.val < source.length) :
    triple_block source pos quote window ⦃ r => r.2 = true → pos.val < r.1.val ∧
      r.1.val ≤ source.length ∧ PlainSpan source quote pos.val r.1.val ⦄ := by
  unfold triple_block
  split
  · simp
  step as ⟨remaining, hr⟩
  simp only [TRIPLE_BLOCK]
  split
  · simp
  have hw : pos.val + 16 ≤ source.length := by scalar_tac
  step as ⟨next, hn⟩
  unfold plain_block
  step with plain_block_loop_spec source pos quote true 0#usize hw as ⟨b, hb⟩
  intro hplain
  refine ⟨by scalar_tac, by scalar_tac, ?_⟩
  rw [show next.val = pos.val + 16 by scalar_tac]
  exact hb hplain

theorem scan_triple_loop_spec (source : Slice U8) (quote_at : Usize) (kind : Literal)
    (quote : U8) (pos window : Usize) (hq : quote ≠ 0#u8) (hs : source.length + 2 ≤ Usize.max) :
    scan_triple_loop source quote_at kind quote pos window ⦃ r => After source pos.val r ⦄ := by
  unfold scan_triple_loop
  dsimp only
  split
  next hlt =>
    step with triple_block_spec source pos quote window hlt as ⟨next, plain, hb⟩
    split
    · obtain ⟨hg, hbound, _⟩ := hb ‹plain = true›
      apply WP.spec_mono (scan_triple_loop_spec source quote_at kind quote next next hq hs)
      intro r hr
      exact after_mono _ _ _ r (Nat.le_of_lt hg) hr
    step as ⟨b0, hb0⟩
    have hskip : skip_character source pos quote_at kind >>= (fun r =>
        core.result.Result.Insts.CoreOpsTry.branch r >>= fun cf =>
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            scan_triple_loop source quote_at kind quote val next
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Usize (core.convert.FromSame error.LexError) residual)
        ⦃ r => After source pos.val r ⦄ := by
      step with skip_character_spec source pos quote_at kind hlt hs as ⟨r, hr⟩
      step as ⟨cf, hcf⟩
      rcases r with v | err
      · obtain ⟨v1, v2⟩ := hr v rfl
        subst hcf
        apply WP.spec_mono (scan_triple_loop_spec source quote_at kind quote v next hq hs)
        intro r hr2
        exact after_mono _ _ _ r (Nat.le_of_lt v1) hr2
      · subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, After]
    split
    · step as ⟨i2, hi2⟩
      step with cursor.byte_at_val_spec as ⟨b1, hb11, hb12⟩
      split
      · next he1 =>
        step as ⟨i4, hi4⟩
        step with cursor.byte_at_val_spec as ⟨b2, hb21, hb22⟩
        split
        · next he2 =>
          have g : i4.val < source.length := by
            rcases Nat.lt_or_ge i4.val source.length with g | g
            · exact g
            · rw [hb22 g] at he2
              exact absurd he2.symm hq
          step as ⟨e, he⟩
          exact after_ok _ _ _ (by scalar_tac) (by scalar_tac)
        · exact hskip
      · exact hskip
    · exact hskip
  next =>
    step*
    exact after_err _ _ _
termination_by source.length - pos.val
decreasing_by all_goals scalar_decr_tac

theorem lex_string_spec (source : Slice U8) (start quote_at : Usize) (p : U8)
    (hl : start.val ≤ quote_at.val) (hp : quote_at.val < source.length)
    (hq : source.val[quote_at.val]! ≠ 0#u8) (hs : source.length + 2 ≤ Usize.max) :
    lex_string source start quote_at p ⦃ r => After source start.val r ⦄ := by
  unfold lex_string
  step as ⟨o⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    exact after_err _ _ _
  | some kind =>
    simp only []
    step as ⟨quote, hquote⟩
    have hq' : quote ≠ 0#u8 := by
      intro h0
      apply hq
      rw [← h0, hquote]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show quote_at.val < source.val.length by scalar_tac)]
    have single : scan_single source quote_at kind ⦃ r => After source start.val r ⦄ := by
      unfold scan_single
      step as ⟨q2, hq2⟩
      step as ⟨pos, hpos⟩
      apply WP.spec_mono (scan_single_loop_spec source quote_at kind q2 pos hs)
      intro r hr
      exact after_mono _ _ _ r (by scalar_tac) hr
    step as ⟨i, hi⟩
    step with cursor.byte_at_val_spec as ⟨b1, hb11, hb12⟩
    split
    · step as ⟨i2, hi2⟩
      step with cursor.byte_at_val_spec as ⟨b2, hb21, hb22⟩
      split
      · next he2 =>
        have g : i2.val < source.length := by
          rcases Nat.lt_or_ge i2.val source.length with g | g
          · exact g
          · rw [hb22 g] at he2
            exact absurd he2.symm hq'
        unfold scan_triple
        step as ⟨q3, hq3⟩
        step as ⟨pos, hpos⟩
        have hq3' : q3 ≠ 0#u8 := by rw [hq3, ← hquote]; exact hq'
        apply WP.spec_mono (scan_triple_loop_spec source quote_at kind q3 pos pos hq3' hs)
        intro r hr
        exact after_mono _ _ _ r (by scalar_tac) hr
      · exact single
    · exact single

end seedbed_python.lexer.string
