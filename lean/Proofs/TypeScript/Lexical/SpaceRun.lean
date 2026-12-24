import Proofs.TypeScript.Lexical.Space

namespace Spec.TypeScript

inductive SpacePrefix (src : Source) : Nat → Nat → Prop
  | empty (pos : Nat) : SpacePrefix src pos pos
  | cons {pos next stop} (first : whiteSpace src pos = some next)
      (rest : SpacePrefix src next stop) : SpacePrefix src pos stop

theorem SpacePrefix.bounds {src : Source} {pos stop : Nat} (h : SpacePrefix src pos stop) :
    pos ≤ stop ∧ (pos < stop → stop ≤ src.length) := by
  induction h with
  | empty => exact ⟨le_rfl, fun hn => False.elim (Nat.lt_irrefl _ hn)⟩
  | cons first _ ih =>
    obtain ⟨hl, hh⟩ := whiteSpace_progress first
    refine ⟨Nat.le_trans hl.le ih.1, fun _ => ?_⟩
    rcases Nat.eq_or_lt_of_le ih.1 with he | ht
    · exact he ▸ hh
    · exact ih.2 ht

theorem SpacePrefix.run {src : Source} {pos stop : Nat} (h : SpacePrefix src pos stop) :
    spaceRun src pos = spaceRun src stop := by
  induction h with
  | empty => rfl
  | cons first _ ih => rw [spaceRun_step, first]; exact ih

theorem spaceRun_complete (src : Source) (pos : Nat) :
    SpacePrefix src pos (spaceRun src pos) ∧ whiteSpace src (spaceRun src pos) = none := by
  rw [spaceRun_step]
  cases h : whiteSpace src pos with
  | none => exact ⟨.empty _, h⟩
  | some next =>
    obtain ⟨hl, hh⟩ := whiteSpace_progress h
    obtain ⟨rest, last⟩ := spaceRun_complete src next
    exact ⟨.cons h rest, last⟩
termination_by src.length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

theorem spaceRun_eq_iff {src : Source} {pos stop : Nat} :
    spaceRun src pos = stop ↔ SpacePrefix src pos stop ∧ whiteSpace src stop = none := by
  constructor
  · rintro rfl
    exact spaceRun_complete src pos
  · rintro ⟨hs, he⟩
    rw [hs.run, spaceRun_step, he]

theorem spaceRun_longest {src : Source} {pos stop : Nat} (h : SpacePrefix src pos stop) :
    stop ≤ spaceRun src pos := by
  rw [h.run]
  exact (spaceRun_complete src stop).1.bounds.1

theorem spaceCursor_eq (src : Source) (pos : Nat) : spaceCursor src pos = spaceRun src pos := by
  rw [spaceCursor, spaceRun_step]
  cases h : whiteSpace src pos with
  | none => rfl
  | some next =>
    have hp := whiteSpace_progress h
    simpa [hp] using spaceCursor_eq src next
termination_by src.length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hp.1 hp.2) hp.1

end Spec.TypeScript
