import Proofs.TypeScript.Lexical.Replay
import Proofs.TypeScript.Parser.FullMeaning
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Full.FileWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal (replay_empty replay_step)

def Word.text : Word → List Nat
  | .Await => Initial.ascii "await"
  | .Defer => Initial.ascii "defer"
  | .This => Initial.ascii "this"
  | .Meta => Initial.ascii "meta"
  | .New => Initial.ascii "new"
  | .Constructor => Initial.ascii "constructor"

private theorem width_spec (w : Word) : width w ⦃ r => r.val = w.text.length ⦄ := by
  cases w <;> exact (WP.spec_ok _).mpr rfl

private theorem letter_spec (w : Word) (i : Usize) (h : i.val < w.text.length) :
    letter w i ⦃ r => r.val = w.text[i.val] ⦄ := by
  have bound : i.val < 11 := Nat.lt_of_lt_of_le h (by cases w <;> decide)
  have positions : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize ∨ i = 3#usize ∨
      i = 4#usize ∨ i = 5#usize ∨ i = 6#usize ∨ i = 7#usize ∨ i = 8#usize ∨
      i = 9#usize ∨ i = 10#usize := by
    scalar_tac
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;>
    first | exact (WP.spec_ok _).mpr rfl | (exfalso; revert h; decide)

private theorem spell_steps (src : Slice U8) (span : text.Span) (w : Word) (pos i : Usize) :
    spells_loop src span.stop w pos i ⦃ r => r =
      (replayName (specSource src) pos.val span.stop.val == some (w.text.drop i.val)) ⦄ := by
  unfold spells_loop
  step with width_spec w as ⟨len, hlen⟩
  split
  · have hi : i.val < w.text.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi, replay_step]
    step with scanner.name.replay_unit_spec src pos span.stop as ⟨u, hu⟩
    rw [← hu]
    cases u with
    | none => exact (WP.spec_ok _).mpr rfl
    | some u =>
      simp only [Option.map_some, scanner.identifier.specUnit]
      split
      · rw [ite_eq_right (show ¬pos.val < u.next.val by scalar_tac)]
        exact (WP.spec_ok _).mpr rfl
      · rw [ite_eq_left (show pos.val < u.next.val by scalar_tac)]
        step with letter_spec w i hi as ⟨c, hc⟩
        split
        · rw [ite_eq_right (show u.value.val ≠ w.text[i.val] by scalar_tac)]
          exact (WP.spec_ok _).mpr rfl
        · rw [ite_eq_left (show u.value.val = w.text[i.val] by scalar_tac)]
          step as ⟨j, hj⟩
          rw [← hj]
          exact spell_steps src span w u.next j
  · rw [List.drop_eq_nil_of_le (show w.text.length ≤ i.val by scalar_tac), replay_empty, WP.spec_ok]
    by_cases h : pos = span.stop
    · simp [h]
    · have h' : pos.val ≠ span.stop.val := by scalar_tac
      simp [h, h']
termination_by w.text.length - i.val
decreasing_by scalar_decr_tac

theorem spells_eq (src : Slice U8) (span : text.Span) (w : Word) :
    spells src span w = ok
      (replayName (specSource src) span.start.val span.stop.val == some w.text) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (spell_steps src span w span.start 0#usize)
  exact eq

end seedbed_typescript.parser.full.file_module
