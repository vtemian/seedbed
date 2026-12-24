import Proofs.TypeScript.Lexical.SpaceClass
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.space

open Spec.TypeScript

@[step]
theorem scan_white_space_spec (src : Slice U8) (pos : Usize) :
    scan_white_space src pos ⦃ r =>
      r.map (·.val) = whiteSpace (specSource src) pos.val ⦄ := by
  unfold scan_white_space whiteSpace matchScalar
  step as ⟨entry, h⟩
  rw [← h]
  cases entry with
  | Err => simp [utf8.specCharacter]
  | Ok opt =>
    cases opt with
    | none => simp [utf8.specCharacter]
    | some s =>
      step as ⟨b, hb⟩
      simp only [utf8.specCharacter, ← hb]
      split <;> simp

theorem space_run_loop_spec (src : Slice U8) (pos : Usize) :
    space_run_loop pos src ⦃ r => r.val = spaceRun (specSource src) pos.val ⦄ := by
  unfold space_run_loop
  step as ⟨entry, h⟩
  rw [spaceRun_step, ← h]
  cases entry with
  | none => simp
  | some next =>
    have hs : whiteSpace (specSource src) pos.val = some next.val := h.symm
    obtain ⟨hl, hh⟩ := whiteSpace_progress hs
    exact space_run_loop_spec src next
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem space_run_spec (src : Slice U8) (pos : Usize) :
    space_run src pos ⦃ r => r.val = spaceRun (specSource src) pos.val ⦄ :=
  space_run_loop_spec src pos

theorem space_run_longest (src : Slice U8) (pos : Usize) :
    space_run src pos ⦃ r =>
      SpacePrefix (specSource src) pos.val r.val ∧
      ∀ stop, SpacePrefix (specSource src) pos.val stop → stop ≤ r.val ⦄ := by
  apply WP.spec_mono (space_run_spec src pos)
  intro r h
  rw [h]
  exact ⟨(spaceRun_complete _ _).1, fun _ hs => spaceRun_longest hs⟩

end seedbed_typescript.scanner.space
