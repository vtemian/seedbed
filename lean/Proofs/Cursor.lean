import Aeneas
import SeedbedPython.Funs
import Proofs.Spec
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.cursor

@[step]
theorem byte_at_spec (source : Slice U8) (pos : Usize) :
  byte_at source pos ⦃ _ => True ⦄ := by
  unfold byte_at
  dsimp only
  split
  · step
  · simp

@[step]
theorem is_name_start_spec (byte : U8) :
  is_name_start byte ⦃ _ => True ⦄ := by
  unfold is_name_start
  repeat (first | split | simp)

@[step]
theorem is_digit_spec (byte : U8) :
  is_digit byte ⦃ _ => True ⦄ := by
  unfold is_digit
  repeat (first | split | simp)

@[step]
theorem is_name_continue_spec (byte : U8) :
  is_name_continue byte ⦃ _ => True ⦄ := by
  unfold is_name_continue
  step*

@[step]
theorem is_line_end_spec (byte : U8) :
  is_line_end byte ⦃ _ => True ⦄ := by
  unfold is_line_end
  split <;> simp

theorem getElem!_of_lt (l : List U8) (i : Nat) (h : i < l.length) : l[i]! = l[i] := by
  simp [h]

def CommentSpan (source : Slice U8) (start stop : Nat) : Prop :=
  ∀ i (hi : i < source.val.length), start ≤ i → i < stop →
    source.val[i].val ≠ 13 ∧ source.val[i].val ≠ 10

private theorem comment_block_loop_spec (source : Slice U8) (pos i : Usize) (plain : Bool)
    (h : pos.val + 16 ≤ source.length) :
    comment_block_loop source pos i plain ⦃ r => r = true → plain = true ∧
      CommentSpan source (pos.val + i.val) (pos.val + 16) ⦄ := by
  unfold comment_block_loop
  split
  next inside =>
    simp only [COMMENT_BLOCK] at inside
    step as ⟨j, hj⟩
    step as ⟨byte, hb⟩
    step as ⟨k, hk⟩
    refine WP.spec_mono (comment_block_loop_spec source pos k _ h) ?_
    intro r hr yes
    obtain ⟨both, tail⟩ := hr yes
    simp only [Bool.and_eq_true, bne_iff_ne] at both
    refine ⟨both.1, fun p hp hle hlt => ?_⟩
    by_cases he : p = j.val
    · subst p
      rw [← hb]
      exact ⟨fun h => both.2.1 (UScalar.eq_of_val_eq h),
        fun h => both.2.2 (UScalar.eq_of_val_eq h)⟩
    · exact tail p hp (by scalar_tac) hlt
  next outside =>
    simp only [COMMENT_BLOCK] at outside
    rw [WP.spec_ok]
    exact fun yes => ⟨yes, fun p hp hle hlt => by scalar_tac⟩
termination_by COMMENT_BLOCK.val - i.val
decreasing_by scalar_decr_tac

private theorem comment_block_spec (source : Slice U8) (pos : Usize)
    (h : pos.val + 16 ≤ source.length) :
    comment_block source pos ⦃ r => r = true → CommentSpan source pos.val (pos.val + 16) ⦄ := by
  unfold comment_block
  refine WP.spec_mono (comment_block_loop_spec source pos 0#usize true h) ?_
  exact fun _ hr yes => (hr yes).2

private theorem comment_prefix_loop_spec (source : Slice U8) (start pos : Usize)
    (hs : start.val ≤ pos.val) (hb : pos.val ≤ source.length)
    (hp : CommentSpan source start.val pos.val) :
    comment_prefix_loop source pos ⦃ e =>
      start.val ≤ e.val ∧ e.val ≤ source.length ∧ CommentSpan source start.val e.val ⦄ := by
  unfold comment_prefix_loop
  dsimp only
  split
  · step as ⟨remaining, hr⟩
    simp only [COMMENT_BLOCK]
    split
    · step with comment_block_spec source pos (by scalar_tac) as ⟨b, hg⟩
      split
      · step as ⟨next, hn⟩
        apply comment_prefix_loop_spec source start next (by scalar_tac) (by scalar_tac)
        intro j hj hj1 hj2
        rcases Nat.lt_or_ge j pos.val with h | h
        · exact hp j hj hj1 h
        · exact hg ‹b = true› j hj h (by scalar_tac)
      · exact (WP.spec_ok pos).mpr ⟨hs, hb, hp⟩
    · exact (WP.spec_ok pos).mpr ⟨hs, hb, hp⟩
  · exact (WP.spec_ok pos).mpr ⟨hs, hb, hp⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem comment_prefix_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    comment_prefix source start ⦃ e =>
      start.val ≤ e.val ∧ e.val ≤ source.length ∧ CommentSpan source start.val e.val ⦄ :=
  comment_prefix_loop_spec source start start (Nat.le_refl _) h
    (fun j hj hj1 hj2 => by scalar_tac)

@[step]
theorem scan_comment_loop_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
  scan_comment_loop source pos ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold scan_comment_loop
  dsimp only
  split
  next =>
    step
    step
    split
    next =>
      simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h⟩
    next =>
      step as ⟨ pos1, hpos1 ⟩
      step as ⟨ r, h1, h2 ⟩
      exact ⟨by scalar_tac, h2⟩
  next =>
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_comment_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_comment source start ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold scan_comment
  step with comment_prefix_spec source start h as ⟨pos, hs, hb, _⟩
  refine WP.spec_mono (scan_comment_loop_spec source pos hb) ?_
  exact fun _ hr => ⟨hs.trans hr.1, hr.2⟩

theorem byte_at_val_spec (source : Slice U8) (pos : Usize) :
  byte_at source pos ⦃ b =>
    (pos.val < source.length → b = source.val[pos.val]!) ∧
    (source.length ≤ pos.val → b = 0#u8) ⦄ := by
  unfold byte_at
  dsimp only
  split
  next hlt =>
    step as ⟨ b, hb ⟩
    refine ⟨fun hp => by rw [getElem!_of_lt _ _ hp, hb], fun hp => absurd hp (by scalar_tac)⟩
  next hlt =>
    simp only [WP.spec_ok]
    exact ⟨fun hp => absurd hp (by scalar_tac), by simp⟩

theorem getElem!_eq_zero (source : Slice U8) (i : Nat) (h : source.length ≤ i) :
    source.val[i]! = 0#u8 := by
  have h' : source.val.length ≤ i := by scalar_tac
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h']
  rfl

theorem lt_of_ne_zero (source : Slice U8) (i : Nat) (h : source.val[i]! ≠ 0#u8) :
    i < source.length := by
  rcases Nat.lt_or_ge i source.length with g | g
  · exact g
  · exact absurd (getElem!_eq_zero source i g) h

theorem byte_at_eq_spec (source : Slice U8) (pos : Usize) :
  byte_at source pos ⦃ b => b = source.val[pos.val]! ⦄ := by
  unfold byte_at
  dsimp only
  split
  next hlt =>
    step as ⟨ b, hb ⟩
    rw [getElem!_of_lt _ _ (by scalar_tac), hb]
  next hlt =>
    simp only [WP.spec_ok]
    exact (getElem!_eq_zero source pos.val (by scalar_tac)).symm

def Blank (source : Slice U8) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → GapByte source lo hi j

theorem gapByte_mono {source : Slice U8} {lo hi lo' hi' j : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (h : GapByte source lo hi j) : GapByte source lo' hi' j := by
  rcases h with h | h | h | ⟨k, hk1, hk2, hk3, hk⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨k, Nat.le_trans h1 hk1, hk2, hk3, ?_⟩))
    rcases hk with ⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inl ⟨a, b, Nat.le_trans c h2⟩
    · exact Or.inr (Or.inl ⟨a, b, c, Nat.le_trans d h2⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, Nat.le_trans d h2⟩)

theorem blank_trans {source : Slice U8} {lo mid hi : Nat} (h1 : Blank source lo mid)
    (h2 : Blank source mid hi) (hl : lo ≤ mid) (hm : mid ≤ hi) : Blank source lo hi := by
  intro j hj1 hj2
  rcases Nat.lt_or_ge j mid with h | h
  · exact gapByte_mono (Nat.le_refl _) hm (h1 j hj1 h)
  · exact gapByte_mono hl (Nat.le_refl _) (h2 j h hj2)

theorem blank_empty (source : Slice U8) (lo : Nat) : Blank source lo lo :=
  fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)

theorem blank_byte (source : Slice U8) (j : Nat)
    (h : source.val[j]! = 32#u8 ∨ source.val[j]! = 9#u8 ∨ source.val[j]! = 12#u8) :
    Blank source j (j + 1) := by
  intro i hi1 hi2
  have hij : i = j := Nat.le_antisymm (Nat.le_of_lt_succ hi2) hi1
  subst hij
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem blank_continuation (source : Slice U8) (k e : Nat) (hk : source.val[k]! = 92#u8)
    (h : (source.val[k + 1]! = 10#u8 ∧ e = k + 2) ∨
      (source.val[k + 1]! = 13#u8 ∧ source.val[k + 2]! = 10#u8 ∧ e = k + 3) ∨
      (source.val[k + 1]! = 13#u8 ∧ source.val[k + 2]! ≠ 10#u8 ∧ e = k + 2)) :
    Blank source k e := by
  intro j hj1 hj2
  refine Or.inr (Or.inr (Or.inr ⟨k, Nat.le_refl _, hj1, hk, ?_⟩))
  rcases h with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · exact Or.inl ⟨a, hj2, Nat.le_refl _⟩
  · exact Or.inr (Or.inl ⟨a, b, hj2, Nat.le_refl _⟩)
  · exact Or.inr (Or.inr ⟨a, b, hj2, Nat.le_refl _⟩)

theorem is_line_end_val (byte : U8) :
  is_line_end byte ⦃ b => (b = true ↔ (byte = 10#u8 ∨ byte = 13#u8)) ⦄ := by
  unfold is_line_end
  by_cases h1 : byte = 10#u8
  · simp [h1]
  · simp [h1]

theorem line_end_width_spec (source : Slice U8) (pos : Usize) :
  line_end_width source pos ⦃ w =>
    (w.val = 0 ∧ source.val[pos.val]! ≠ 10#u8 ∧ source.val[pos.val]! ≠ 13#u8) ∨
    (w.val = 1 ∧ source.val[pos.val]! = 10#u8) ∨
    (w.val = 1 ∧ source.val[pos.val]! = 13#u8 ∧ source.val[pos.val + 1]! ≠ 10#u8) ∨
    (w.val = 2 ∧ source.val[pos.val]! = 13#u8 ∧ source.val[pos.val + 1]! = 10#u8) ⦄ := by
  unfold line_end_width
  step with byte_at_eq_spec as ⟨ b, hb ⟩
  split
  next h13 =>
    have hlt : pos.val < source.length := lt_of_ne_zero source _ (by rw [← hb, h13]; decide)
    step as ⟨ i, hi ⟩
    step with byte_at_eq_spec as ⟨ b1, hb1 ⟩
    have hi' : i.val = pos.val + 1 := by scalar_tac
    split
    next h10 =>
      simp only [WP.spec_ok]
      refine Or.inr (Or.inr (Or.inr ⟨rfl, by rw [← hb, h13], by rw [← hi', ← hb1, h10]⟩))
    next h10 =>
      step with is_line_end_val as ⟨ c, hc ⟩
      split
      next =>
        simp only [WP.spec_ok]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [← hb, h13], by rw [← hi', ← hb1]; exact h10⟩))
      next hc0 =>
        exact absurd (hc.mpr (Or.inr h13)) hc0
  next h13 =>
    step with is_line_end_val as ⟨ c, hc ⟩
    split
    next hc1 =>
      simp only [WP.spec_ok]
      rcases hc.mp hc1 with h10 | h13'
      · exact Or.inr (Or.inl ⟨rfl, by rw [← hb, h10]⟩)
      · exact absurd h13' h13
    next hc0 =>
      simp only [WP.spec_ok]
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · intro h10
        exact hc0 (hc.mpr (Or.inl (by rw [hb, h10])))
      · intro h13'
        exact hc0 (hc.mpr (Or.inr (by rw [hb, h13'])))

theorem continuation_end_spec (source : Slice U8) (k : Usize) (hk : k.val < source.length)
    (hb : source.val[k.val]! = 92#u8) :
  continuation_end source k ⦃ r => match r with
    | .Ok e => k.val + 2 ≤ e.val ∧ e.val < source.length ∧ Blank source k.val e.val
    | .Err _ => True ⦄ := by
  unfold continuation_end
  step as ⟨ i, hi ⟩
  step with line_end_width_spec source i as ⟨ w, hw ⟩
  have hi' : i.val = k.val + 1 := by scalar_tac
  rw [hi'] at hw
  rcases hw with ⟨h0, _, _⟩ | ⟨h1, h10⟩ | ⟨h1, h13, h10⟩ | ⟨h2, h13, h10⟩
  · step as ⟨ e, he ⟩
    split
    · simp
    · next hw => exact absurd (by scalar_tac) hw
  · have g := lt_of_ne_zero source _ (by rw [h10]; decide)
    step as ⟨ e, he ⟩
    split
    · simp
    · split
      · simp
      · simp only [WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac, ?_⟩
        exact blank_continuation source _ _ hb (Or.inl ⟨h10, by scalar_tac⟩)
  · have g := lt_of_ne_zero source _ (by rw [h13]; decide)
    step as ⟨ e, he ⟩
    split
    · simp
    · split
      · simp
      · simp only [WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac, ?_⟩
        exact blank_continuation source _ _ hb (Or.inr (Or.inr ⟨h13, h10, by scalar_tac⟩))
  · have g := lt_of_ne_zero source _ (by rw [h10]; decide)
    step as ⟨ e, he ⟩
    split
    · simp
    · split
      · simp
      · simp only [WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac, ?_⟩
        exact blank_continuation source _ _ hb (Or.inr (Or.inl ⟨h13, h10, by scalar_tac⟩))

theorem starts_gap_spec (byte : U8) :
  starts_gap byte ⦃ b => b = true →
    byte = 32#u8 ∨ byte = 9#u8 ∨ byte = 12#u8 ∨ byte = 92#u8 ⦄ := by
  unfold starts_gap is_blank
  simp only [FORM_FEED]
  by_cases h1 : byte = 32#u8
  · simp [h1]
  · by_cases h2 : byte = 9#u8
    · simp [h2]
    · by_cases h3 : byte = 12#u8
      · simp [h3]
      · simp [h1, h2, h3]

theorem skip_blank_spec (source : Slice U8) (pos : Usize) (hp : pos.val < source.length)
    (hg : source.val[pos.val]! = 32#u8 ∨ source.val[pos.val]! = 9#u8 ∨
      source.val[pos.val]! = 12#u8 ∨ source.val[pos.val]! = 92#u8) :
  skip_blank source pos ⦃ r => match r with
    | .Ok e => pos.val < e.val ∧ e.val ≤ source.length ∧ Blank source pos.val e.val
    | .Err _ => True ⦄ := by
  unfold skip_blank
  step as ⟨ b, hb ⟩
  have hb' : b = source.val[pos.val]! := by rw [getElem!_of_lt _ _ (by scalar_tac), hb]
  split
  next h92 =>
    apply WP.spec_mono (continuation_end_spec source pos hp (by rw [← hb', h92]))
    intro r hr
    rcases r with e | err
    · exact ⟨by scalar_tac, by scalar_tac, hr.2.2⟩
    · trivial
  next h92 =>
    step as ⟨ e, he ⟩
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    have he' : e.val = pos.val + 1 := by scalar_tac
    rw [he']
    apply blank_byte
    rcases hg with g | g | g | g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr g)
    · exact absurd (by rw [hb', g]) h92

theorem scan_blanks_loop_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
  scan_blanks_loop source pos ⦃ r => match r with
    | .Ok e => pos.val ≤ e.val ∧ e.val ≤ source.length ∧ Blank source pos.val e.val
    | .Err _ => True ⦄ := by
  unfold scan_blanks_loop
  dsimp only
  split
  next hlt =>
    step as ⟨ b, hb ⟩
    have hb' : b = source.val[pos.val]! := by rw [getElem!_of_lt _ _ (by scalar_tac), hb]
    step with starts_gap_spec as ⟨ g, hg ⟩
    split
    next hgt =>
      step with skip_blank_spec source pos hlt (hb' ▸ hg hgt) as ⟨ r, hr ⟩
      rcases r with e | err
      · obtain ⟨h1, h2, h3⟩ := hr
        step as ⟨ cf, hcf ⟩
        subst hcf
        apply WP.spec_mono (scan_blanks_loop_spec source e h2)
        intro r hr
        rcases r with e2 | err
        · obtain ⟨g1, g2, g3⟩ := hr
          exact ⟨by scalar_tac, g2, blank_trans h3 g3 (by scalar_tac) g1⟩
        · trivial
      · step as ⟨ cf, hcf ⟩
        subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    next hgt =>
      simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h, blank_empty source _⟩
  next hlt =>
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h, blank_empty source _⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem scan_blanks_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_blanks source start ⦃ r => match r with
    | .Ok e => start.val ≤ e.val ∧ e.val ≤ source.length ∧ Blank source start.val e.val
    | .Err _ => True ⦄ :=
  scan_blanks_loop_spec source start h

end seedbed_python.lexer.cursor
