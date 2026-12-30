import Proofs.Rust.Input
import Spec.Rust.Word
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem asciiWordEnd_continuation (src : Source) (pos : Nat) :
    asciiWordEnd src pos false =
      pos + ((src.drop pos).takeWhile fun b => asciiWordByte b false).length := by
  unfold asciiWordEnd
  cases src.drop pos with
  | nil => rfl
  | cons b rest =>
    cases h : asciiWordByte b false <;> simp [h, Nat.add_assoc, Nat.add_comm 1]

theorem asciiWordEnd_step (src : Source) (pos : Nat) (first : Bool) :
    asciiWordEnd src pos first =
      match src[pos]? with
      | none => pos
      | some byte => if asciiWordByte byte first then asciiWordEnd src (pos + 1) false else pos := by
  by_cases hp : pos < src.length
  · rw [List.getElem?_eq_getElem hp, asciiWordEnd_continuation]
    unfold asciiWordEnd
    rw [List.drop_eq_getElem_cons hp]
  · have he := Nat.le_of_not_gt hp
    simp [asciiWordEnd, List.getElem?_eq_none he, List.drop_eq_nil_of_le he]

inductive AsciiWordRun (src : Source) : Nat → Bool → Nat → Prop
  | endOfInput {pos first} (h : src[pos]? = none) : AsciiWordRun src pos first pos
  | stop {pos first b} (h : src[pos]? = some b) (miss : asciiWordByte b first = false) :
      AsciiWordRun src pos first pos
  | more {pos first b stop} (h : src[pos]? = some b) (hit : asciiWordByte b first = true)
      (rest : AsciiWordRun src (pos + 1) false stop) : AsciiWordRun src pos first stop

theorem asciiWordEnd_run (src : Source) (pos : Nat) (first : Bool) :
    AsciiWordRun src pos first (asciiWordEnd src pos first) := by
  rw [asciiWordEnd_step]
  cases h : src[pos]? with
  | none => exact .endOfInput h
  | some byte =>
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp h
    dsimp only
    cases he : asciiWordByte byte first
    · exact .stop h he
    · exact .more h he (asciiWordEnd_run src (pos + 1) false)
termination_by src.length - pos
decreasing_by scalar_tac

theorem asciiWordEnd_iff {src : Source} {pos stop : Nat} {first : Bool} :
    asciiWordEnd src pos first = stop ↔ AsciiWordRun src pos first stop := by
  refine ⟨fun h => h ▸ asciiWordEnd_run _ _ _, fun h => ?_⟩
  induction h with
  | endOfInput h => rw [asciiWordEnd_step, h]
  | stop h miss => rw [asciiWordEnd_step, h]; simp [miss]
  | more h hit _ ih => rw [asciiWordEnd_step, h]; simp [hit, ih]

theorem AsciiWordRun.bounds {src : Source} {pos stop : Nat} {first : Bool}
    (h : AsciiWordRun src pos first stop) : pos ≤ stop ∧ (pos < stop → stop ≤ src.length) := by
  induction h with
  | endOfInput | stop => simp
  | more h _ _ ih =>
    obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp h
    constructor <;> scalar_tac

end Spec.Rust

namespace seedbed_rust.word

open Spec.Rust

@[step]
theorem ascii_word_byte_spec (byte : U8) (first : Bool) :
    ascii_word_byte byte first ⦃ r => r = asciiWordByte byte.val first ⦄ := by
  unfold ascii_word_byte
  split
  · simp only [WP.spec_ok]
    rfl
  next hn =>
    have h : byte.val ≠ 95 := fun e => hn (UScalar.eq_of_val_eq e)
    repeat' split
    all_goals
      simp only [WP.spec_ok]
      apply Bool.eq_iff_iff.mpr
      cases first <;> simp [asciiWordByte, h] <;> scalar_tac

theorem ascii_word_end_loop_spec (src : Slice U8) (pos : Usize) (first : Bool) :
    ascii_word_end_loop src pos first ⦃ r =>
      r.val = asciiWordEnd (specSource src) pos.val first ⦄ := by
  unfold ascii_word_end_loop
  rw [asciiWordEnd_step, specSource, List.getElem?_map]
  dsimp only
  split
  · step as ⟨byte, hb⟩
    step as ⟨b, he⟩
    rw [List.getElem?_eq_getElem (by scalar_tac)]
    simp only [Option.map_some, ← hb, ← he]
    cases b
    · simp
    · simp only [↓reduceIte]
      step as ⟨next, hn⟩
      rw [← hn]
      exact ascii_word_end_loop_spec src next false
  · rw [List.getElem?_eq_none (by scalar_tac)]
    simp
termination_by src.length - pos.val
decreasing_by scalar_tac

@[step]
theorem ascii_word_end_spec (src : Slice U8) (pos : Usize) :
    ascii_word_end src pos ⦃ r => r.val = asciiWordEnd (specSource src) pos.val true ⦄ :=
  ascii_word_end_loop_spec src pos true

end seedbed_rust.word
