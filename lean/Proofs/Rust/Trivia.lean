import Proofs.Rust.Block
import Proofs.Rust.Token
import Proofs.Rust.Whitespace
import Spec.Rust.Trivia
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem triviaToken_bounds (src : Source) (pos : Nat) :
    match triviaToken src pos with
    | .ok none => True
    | .ok (some t) => t.start = pos ∧ pos < t.stop ∧ t.stop ≤ src.length ∧ t.kind ≠ .eof
    | .error e => pos ≤ e.start ∧ e.start < e.stop ∧ e.stop ≤ src.length := by
  have hw := (whitespaceEnd_complete src pos).1.bounds
  have hl := lineComment_bounds src pos
  have hb := blockComment_bounds src pos
  unfold triviaToken
  dsimp only
  by_cases he : whitespaceEnd src pos = pos
  · rw [ite_eq_left he]
    rcases h : lineComment src pos with i | (_ | ⟨style, stop⟩)
    · rw [h] at hl
      dsimp only at hl
      simp
      constructor <;> scalar_tac
    · rcases hc : blockComment src pos with (⟨style, i⟩ | i) | (_ | ⟨style, stop⟩)
      all_goals
        rw [hc] at hb
        dsimp only at hb
        simp
      all_goals constructor <;> scalar_tac
    · rw [h] at hl
      dsimp only at hl
      simp
      exact ⟨by scalar_tac, hl.2⟩
  · rw [ite_eq_right he]
    simp
    exact ⟨by scalar_tac, hw.2 (by scalar_tac)⟩

theorem triviaToken_miss (src : Source) (pos : Nat) :
    triviaToken src pos = .ok none ↔ whitespaceEnd src pos = pos ∧
      lineComment src pos = .ok none ∧ blockComment src pos = .ok none := by
  unfold triviaToken
  dsimp only
  repeat' split
  all_goals simp [*]

theorem triviaStep_token (src : Source) (pos : Nat) :
    triviaStep src pos =
      match triviaToken src pos with
      | .ok (some ⟨.whitespace, _, stop⟩)
      | .ok (some ⟨.line .ordinary, _, stop⟩)
      | .ok (some ⟨.block .ordinary, _, stop⟩) => stop
      | _ => pos := by
  unfold triviaStep triviaToken
  dsimp only
  by_cases hw : whitespaceEnd src pos = pos
  · simp only [ite_eq_left hw]
    by_cases hl : lineComment src pos = .ok none
    · rw [hl]
      rcases blockComment src pos with (_ | _) | (_ | ⟨(_ | _ | _), _⟩) <;> rfl
    · have hp := (lineComment_miss src pos).not.mp hl
      have hb : blockComment src pos = .ok none := by
        rw [blockComment_miss]
        simp [afterPair, (not_not.mp hp).2]
      rw [hb]
      rcases he : lineComment src pos with _ | (_ | ⟨(_ | _ | _), _⟩)
      · rfl
      · exact (hl he).elim
      all_goals rfl
  · simp [hw]

theorem triviaStep_progress (src : Source) (pos : Nat) :
    triviaStep src pos = pos ∨ pos < triviaStep src pos ∧ triviaStep src pos ≤ src.length := by
  have hw := (whitespaceEnd_complete src pos).1.bounds
  have hl := lineComment_bounds src pos
  have hb := blockComment_bounds src pos
  unfold triviaStep
  dsimp only
  split
  · split
    next stop he =>
      rw [he] at hl
      dsimp only at hl
      exact .inr ⟨by scalar_tac, hl.2⟩
    split
    next stop he =>
      rw [he] at hb
      dsimp only at hb
      exact .inr ⟨by scalar_tac, hb.2⟩
    · exact .inl rfl
  · exact .inr ⟨by scalar_tac, hw.2 (by scalar_tac)⟩

theorem triviaStep_stop (src : Source) (pos : Nat) :
    triviaStep src pos = pos ↔ whitespaceEnd src pos = pos ∧
      (∀ stop, lineComment src pos ≠ .ok (some (.ordinary, stop))) ∧
      (∀ stop, blockComment src pos ≠ .ok (some (.ordinary, stop))) := by
  unfold triviaStep
  dsimp only
  split
  next hw =>
    simp only [hw, true_and]
    split
    next stop he =>
      have hl := lineComment_bounds src pos
      rw [he] at hl
      dsimp only at hl
      exact iff_of_false (by scalar_tac) (fun h => h.1 stop he)
    next miss =>
      split
      next stop he =>
        have hb := blockComment_bounds src pos
        rw [he] at hb
        dsimp only at hb
        exact iff_of_false (by scalar_tac) (fun h => h.2 stop he)
      next other => exact iff_of_true rfl ⟨miss, other⟩
  next hw => simp [hw]

theorem triviaEnd_step (src : Source) (pos : Nat) :
    triviaEnd src pos =
      if triviaStep src pos = pos then pos else triviaEnd src (triviaStep src pos) := by
  rw [triviaEnd]
  rcases triviaStep_progress src pos with h | ⟨hp, hl⟩
  · simp [h]
  · simp [hp.ne', show src.length - triviaStep src pos < src.length - pos by scalar_tac]

theorem triviaEnd_complete (src : Source) (pos : Nat) :
    TriviaPrefix src pos (triviaEnd src pos) ∧
      triviaStep src (triviaEnd src pos) = triviaEnd src pos := by
  rw [triviaEnd_step]
  rcases triviaStep_progress src pos with h | ⟨hp, hl⟩
  · rw [ite_eq_left h]
    exact ⟨.empty _, h⟩
  · rw [ite_eq_right hp.ne']
    obtain ⟨rest, last⟩ := triviaEnd_complete src (triviaStep src pos)
    exact ⟨.cons rfl hp rest, last⟩
termination_by src.length - pos
decreasing_by scalar_tac

theorem TriviaPrefix.bounds {src : Source} {pos stop : Nat} (h : TriviaPrefix src pos stop) :
    pos ≤ stop ∧ (pos < stop → stop ≤ src.length) := by
  induction h with
  | empty => simp
  | @cons pos next _ he hp _ ih =>
    have hs := triviaStep_progress src pos
    rw [he] at hs
    constructor <;> scalar_tac

theorem triviaEnd_longest {src : Source} {pos stop : Nat} (h : TriviaPrefix src pos stop) :
    stop ≤ triviaEnd src pos := by
  induction h with
  | empty => exact (triviaEnd_complete _ _).1.bounds.1
  | cons he hp _ ih =>
    rw [triviaEnd_step, he, ite_eq_right hp.ne']
    exact ih

end Spec.Rust

namespace seedbed_rust.trivia

open Spec.Rust

@[step]
theorem scan_trivia_spec (src : Slice U8) (pos : Usize) :
    scan_trivia src pos ⦃ r => token.specScan pos r = triviaToken (specSource src) pos.val ⦄ := by
  unfold scan_trivia triviaToken
  step as ⟨stop, hs⟩
  rw [← hs]
  by_cases hw : stop = pos
  · subst stop
    simp
    step as ⟨entry, he⟩
    have hl := lineComment_bounds (specSource src) pos.val
    rw [← he] at hl
    rw [← he]
    rcases entry with (_ | ⟨style, next⟩) | i
    · simp [line.specComment]
      step as ⟨item, hi⟩
      have hb := blockComment_bounds (specSource src) pos.val
      rw [← hi] at hb
      rw [← hi]
      rcases item with (_ | ⟨style, next⟩) | (⟨style, start⟩ | i)
      · simp [token.specScan, block.specBlock]
      · simp [token.specScan, token.specKind, block.specBlock]
      · simp [token.specScan, token.specError, token.specIssue, block.specBlock, specSource]
      · simp [block.specBlock, specSource] at hb
        step as ⟨last, heq⟩
        simp [token.specScan, token.specError, token.specIssue, block.specBlock, heq]
    · simp [token.specScan, token.specKind, line.specComment]
    · simp [line.specComment, specSource] at hl
      step as ⟨last, heq⟩
      simp [token.specScan, token.specError, token.specIssue, line.specComment, heq]
  · have hn : stop.val ≠ pos.val := fun h => hw (UScalar.eq_of_val_eq h)
    simp [hw, hn, token.specScan, token.specKind]

@[step]
theorem trivia_step_spec (src : Slice U8) (pos : Usize) :
    trivia_step src pos ⦃ r => r.val = triviaStep (specSource src) pos.val ⦄ := by
  unfold trivia_step triviaStep
  step as ⟨stop, hs⟩
  rw [← hs]
  by_cases hw : stop = pos
  · subst stop
    simp
    step as ⟨entry, he⟩
    rw [← he]
    rcases entry with (_ | ⟨(_ | _ | _), _⟩) | _ <;> simp [line.specComment, line.specStyle]
    all_goals
      step as ⟨item, hi⟩
      rw [← hi]
      rcases item with (_ | ⟨(_ | _ | _), _⟩) | (_ | _) <;>
        simp [block.specBlock, line.specStyle]
  · have hn : stop.val ≠ pos.val := fun h => hw (UScalar.eq_of_val_eq h)
    simp [hw, hn]

theorem trivia_end_loop_spec (src : Slice U8) (pos : Usize) :
    trivia_end_loop src pos ⦃ r => r.val = triviaEnd (specSource src) pos.val ⦄ := by
  unfold trivia_end_loop
  step as ⟨next, he⟩
  rw [triviaEnd_step, ← he]
  split
  · simp [*]
  next hn =>
    have hne : next.val ≠ pos.val := fun h => hn (UScalar.eq_of_val_eq h)
    have h := triviaStep_progress (specSource src) pos.val
    rw [← he] at h
    obtain ⟨hp, hl⟩ := h.resolve_left hne
    rw [ite_eq_right hne]
    exact trivia_end_loop_spec src next
termination_by (specSource src).length - pos.val
decreasing_by scalar_tac

@[step]
theorem trivia_end_spec (src : Slice U8) (pos : Usize) :
    trivia_end src pos ⦃ r => r.val = triviaEnd (specSource src) pos.val ⦄ :=
  trivia_end_loop_spec src pos

end seedbed_rust.trivia
