import Proofs.Rust.Character
import Spec.Rust.Whitespace
open Aeneas Aeneas.Std Result

namespace Spec.Rust

private theorem spaceBytes_step (src : Source) (c width : Nat)
    (hd : Lexical.decode src = some (c, width)) :
    spaceBytes src = if whitespace c then width + spaceBytes (src.drop width) else 0 := by
  unfold spaceBytes
  rw [Lexical.characters_of_decode _ _ _ hd]
  cases h : whitespace c <;> simp [h]

theorem whitespaceEnd_step (src : Source) (pos : Nat) :
    whitespaceEnd src pos =
      match readCharacter src pos with
      | .ok (some (c, next)) => if whitespace c then whitespaceEnd src next else pos
      | _ => pos := by
  unfold whitespaceEnd readCharacter
  by_cases he : pos = src.length
  · subst pos
    simp [spaceBytes, Lexical.characters, Lexical.characters.go]
  rw [ite_eq_right he]
  cases hd : decodeAt src pos with
  | none => simp [spaceBytes, Lexical.characters_of_decode_none (src.drop pos) hd]
  | some p =>
    obtain ⟨c, width⟩ := p
    rw [spaceBytes_step (src.drop pos) c width hd, List.drop_drop]
    simp only
    by_cases h : c = 13 ∧ src[pos + width]? = some 10
    · rw [ite_eq_left h]
      obtain ⟨rfl, hf⟩ := h
      have hlf : Lexical.decode (src.drop (pos + width)) = some (10, 1) := by
        obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hf
        rw [List.drop_eq_getElem_cons hl, he]
        exact Lexical.decode_ascii _ _ (by decide)
      rw [spaceBytes_step _ _ _ hlf, List.drop_drop]
      simp [whitespace, Nat.add_assoc]
    · rw [ite_eq_right h]
      cases hw : whitespace c <;> simp [hw, Nat.add_assoc]

inductive SpacePrefix (src : Source) : Nat → Nat → Prop
  | empty (pos : Nat) : SpacePrefix src pos pos
  | cons {pos c next stop : Nat} (h : readCharacter src pos = .ok (some (c, next)))
      (hw : whitespace c = true) (rest : SpacePrefix src next stop) : SpacePrefix src pos stop

theorem SpacePrefix.bounds {src : Source} {pos stop : Nat} (h : SpacePrefix src pos stop) :
    pos ≤ stop ∧ (pos < stop → stop ≤ src.length) := by
  induction h with
  | empty => simp
  | cons hr _ _ ih =>
    have hb := readCharacter_progress hr
    constructor <;> scalar_tac

theorem whitespaceEnd_complete (src : Source) (pos : Nat) :
    SpacePrefix src pos (whitespaceEnd src pos) ∧
      ∀ c next, readCharacter src (whitespaceEnd src pos) = .ok (some (c, next)) →
        whitespace c = false := by
  rw [whitespaceEnd_step]
  cases hr : readCharacter src pos with
  | error e => exact ⟨.empty _, by simp [hr]⟩
  | ok o =>
    cases o with
    | none => exact ⟨.empty _, by simp [hr]⟩
    | some p =>
      obtain ⟨c, next⟩ := p
      dsimp only
      split
      next hw =>
        obtain ⟨_, hl, hh⟩ := readCharacter_progress hr
        obtain ⟨prefixRun, last⟩ := whitespaceEnd_complete src next
        exact ⟨.cons hr hw prefixRun, last⟩
      next hw =>
        refine ⟨.empty _, ?_⟩
        intro v i h
        rw [hr] at h
        cases h
        simpa using hw
termination_by src.length - pos
decreasing_by scalar_tac

theorem whitespaceEnd_longest {src : Source} {pos stop : Nat} (h : SpacePrefix src pos stop) :
    stop ≤ whitespaceEnd src pos := by
  induction h with
  | empty => exact (whitespaceEnd_complete _ _).1.bounds.1
  | cons hr hw _ ih =>
    rw [whitespaceEnd_step, hr]
    simpa [hw] using ih

end Spec.Rust

namespace seedbed_rust.whitespace

@[step]
theorem whitespace_spec (value : U32) :
    whitespace value ⦃ r => r = Spec.Rust.whitespace value.val ⦄ := by
  unfold whitespace
  repeat' split
  all_goals simp only [WP.spec_ok]
  all_goals try rfl
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp [Spec.Rust.whitespace]
    first
    | scalar_tac
    | have h32 : value.val ≠ 32 := fun h => ‹value = 32#uscalar → False› (UScalar.eq_of_val_eq h)
      have h85 : value.val ≠ 133 := fun h => ‹value = 133#uscalar → False› (UScalar.eq_of_val_eq h)
      scalar_tac

open Spec.Rust

theorem whitespace_end_loop_spec (src : Slice U8) (pos : Usize) :
    whitespace_end_loop pos src ⦃ r => r.val = whitespaceEnd (specSource src) pos.val ⦄ := by
  unfold whitespace_end_loop
  step as ⟨entry, he⟩
  rw [whitespaceEnd_step, ← he]
  cases entry with
  | Err err => simp [input.specCharacter]
  | Ok opt =>
    cases opt with
    | none => simp [input.specCharacter]
    | some p =>
      obtain ⟨value, next⟩ := p
      have hr : readCharacter (specSource src) pos.val = .ok (some (value.val, next.val)) := he.symm
      obtain ⟨_, hl, hh⟩ := readCharacter_progress hr
      simp only [input.specCharacter, Option.map_some]
      step as ⟨b, hb⟩
      rw [← hb]
      cases b
      · simp
      · exact whitespace_end_loop_spec src next
termination_by (specSource src).length - pos.val
decreasing_by scalar_tac

@[step]
theorem whitespace_end_spec (src : Slice U8) (pos : Usize) :
    whitespace_end src pos ⦃ r => r.val = whitespaceEnd (specSource src) pos.val ⦄ :=
  whitespace_end_loop_spec src pos

end seedbed_rust.whitespace
