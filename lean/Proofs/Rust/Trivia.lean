import Proofs.Rust.Block
import Proofs.Rust.Whitespace
import Spec.Rust.Trivia
open Aeneas Aeneas.Std Result

namespace Spec.Rust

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
