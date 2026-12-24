import Proofs.TypeScript.Source
import Spec.TypeScript.KeywordEscape
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.keyword

open Spec.TypeScript

private theorem hasEscape_succ (src : Source) (pos width : Nat) :
    hasEscape src pos (width + 1) =
      match readByte src pos with
      | none => false
      | some step => 92 == step.value || hasEscape src step.next width := by
  by_cases hp : pos < src.length
  · rw [hasEscape, List.drop_eq_getElem_cons hp, List.take_succ_cons, List.contains_cons]
    simp [readByte, hp, hasEscape]
  · have h := Nat.le_of_not_gt hp
    simp [readByte, List.getElem?_eq_none h, hasEscape, List.drop_eq_nil_of_le h]

private theorem has_escape_loop_spec (src : Slice U8) (pos width : Usize) :
    has_escape_loop src pos width ⦃ r => r = hasEscape (specSource src) pos.val width.val ⦄ := by
  unfold has_escape_loop
  split
  · rw [show width.val = width.val - 1 + 1 by scalar_tac, hasEscape_succ]
    step as ⟨entry, he⟩
    rw [← he]
    cases entry with
    | none => simp
    | some s =>
      simp only [Option.map_some, specByteStep]
      split
      · have hb : 92 = s.value.val := by scalar_tac
        simp [hb]
      · have hb : (92 == s.value.val) = false := by simp; scalar_tac
        rw [hb, Bool.false_or]
        step as ⟨left, hl⟩
        rw [← hl]
        exact has_escape_loop_spec src s.next left
  · simp [show width.val = 0 by scalar_tac, hasEscape]
termination_by width.val
decreasing_by scalar_decr_tac

@[step]
theorem has_escape_spec (src : Slice U8) (pos width : Usize) :
    has_escape src pos width ⦃ r => r = hasEscape (specSource src) pos.val width.val ⦄ :=
  has_escape_loop_spec src pos width

end seedbed_typescript.parser.keyword
