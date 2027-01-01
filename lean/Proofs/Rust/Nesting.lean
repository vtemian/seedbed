import Proofs.Rust.Block
import Spec.Rust.Nesting
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem blockEnd_succ (src : Source) (pos d : Nat) :
    blockEnd src pos (d + 1) =
      (blockEnd src pos 0).bind fun mid => blockEnd src mid d := by
  by_cases hp : pos < src.length
  · rw [blockEnd_step _ _ (d + 1) hp, blockEnd_step _ _ 0 hp]
    cases ho : afterPair src pos 47 42 with
    | none =>
      cases hc : afterPair src pos 42 47 with
      | none => exact blockEnd_succ src (pos + 1) d
      | some next => simp
    | some next =>
      obtain ⟨he, hl⟩ := afterPair_progress ho
      dsimp only
      rw [blockEnd_succ src next (d + 1), blockEnd_succ src next 0]
      cases hm : blockEnd src next 0 with
      | none => rfl
      | some mid =>
        obtain ⟨lo, hi⟩ := blockEnd_bounds hm
        exact blockEnd_succ src mid d
  · simp [blockEnd, List.drop_eq_nil_of_le (Nat.le_of_not_gt hp), blockWidth]
termination_by src.length - pos
decreasing_by all_goals scalar_tac

theorem BlockBody.sound {src : Source} {pos stop : Nat} (h : BlockBody src pos stop) :
    blockEnd src pos 0 = some stop := by
  induction h with
  | @close pos stop hc =>
    obtain ⟨he, hl⟩ := afterPair_progress hc
    have hp : pos < src.length := by scalar_tac
    have ho : afterPair src pos 47 42 = none := by
      unfold afterPair at hc ⊢
      split at hc
      next h => simp [h.1]
      · cases hc
    rw [blockEnd_step _ _ _ hp, ho]
    simp [hc]
  | byte hp ho hc _ ih =>
    rw [blockEnd_step _ _ _ hp, ho]
    simpa [hc] using ih
  | @nested pos body finish stop _ ho _ _ _ child rest =>
    obtain ⟨he, hl⟩ := afterPair_progress ho
    rw [blockEnd_step _ _ _ (by scalar_tac), ho]
    dsimp only
    rw [blockEnd_succ src body 0, child]
    exact rest

theorem blockEnd_complete {src : Source} {pos stop : Nat} (h : blockEnd src pos 0 = some stop) :
    BlockBody src pos stop := by
  obtain ⟨lo, hi⟩ := blockEnd_bounds h
  have hp : pos < src.length := by scalar_tac
  rw [blockEnd_step _ _ _ hp] at h
  cases ho : afterPair src pos 47 42 with
  | none =>
    cases hc : afterPair src pos 42 47 with
    | none =>
      simp [ho, hc] at h
      exact .byte hp ho hc (blockEnd_complete h)
    | some next =>
      simp [ho, hc] at h
      exact .close (h ▸ hc)
  | some body =>
    obtain ⟨he, hl⟩ := afterPair_progress ho
    rw [ho] at h
    dsimp only at h
    rw [blockEnd_succ src body 0] at h
    obtain ⟨mid, child, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hm, _⟩ := blockEnd_bounds child
    exact .nested _ ho rfl (blockEnd_complete child) (blockEnd_complete rest)
termination_by src.length - pos
decreasing_by all_goals scalar_tac

theorem blockEnd_none (src : Source) (pos : Nat) :
    blockEnd src pos 0 = none ↔ ¬∃ stop, BlockBody src pos stop := by
  constructor
  · rintro h ⟨stop, body⟩
    rw [body.sound] at h
    cases h
  · intro h
    cases he : blockEnd src pos 0 with
    | none => rfl
    | some stop => exact False.elim (h ⟨stop, blockEnd_complete he⟩)

end Spec.Rust

namespace seedbed_rust.block

open Spec.Rust

theorem block_end_body (src : Slice U8) (pos : Usize) :
    block_end src pos ⦃ r =>
      match r with
      | none => ¬∃ stop, BlockBody (specSource src) pos.val stop
      | some endPos => ∀ stop, BlockBody (specSource src) pos.val stop ↔ stop = endPos.val ⦄ := by
  apply WP.spec_mono (block_end_spec src pos)
  intro r h
  cases r with
  | none => exact (blockEnd_none _ _).mp h.symm
  | some endPos =>
    intro stop
    constructor
    · intro body
      exact Option.some.inj (body.sound.symm.trans h.symm)
    · rintro rfl
      exact blockEnd_complete h.symm

end seedbed_rust.block
