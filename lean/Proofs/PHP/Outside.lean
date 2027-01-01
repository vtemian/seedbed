import Proofs.PHP.Html
import Spec.PHP.Outside
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial

def specKind : Kind → Spec.PHP.Initial.Kind
  | .Html => .html
  | .OpenTag => .openTag
  | .EchoTag => .echoTag
  | .CloseTag => .closeTag
  | .Whitespace => .whitespace
  | .Echo => .echo
  | .Integer => .integer
  | .Plus => .plus
  | .Star => .star
  | .Semicolon => .semicolon
  | .Eof => .eof

def specToken (start : Nat) (t : Token) : Spec.PHP.Initial.Token :=
  ⟨specKind t.kind, start, t.stop.val⟩

open Spec.PHP.Initial in
@[step]
theorem next_outside_spec (src : Slice U8) (pos : Usize) :
    next_outside src pos ⦃ r => specToken pos.val r = nextOutside ((specSource src).drop pos.val) pos.val ⦄ := by
  unfold next_outside nextOutside
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    rw [List.drop_eq_nil_of_le hp]
    simp [specToken, specKind]
  have hp : pos.val < (specSource src).length := by scalar_tac
  have ne : ((specSource src).drop pos.val).isEmpty = false := by
    rw [List.drop_eq_getElem_cons hp]
    rfl
  step as ⟨o, ho⟩
  rw [ne, outside, ← ho]
  cases o with
  | none =>
    step as ⟨stop, hs⟩
    simp [specToken, specKind, located, hs, Spec.PHP.htmlEnd]
  | some p =>
    obtain ⟨kind, width⟩ := p
    have hit : Spec.PHP.opening ((specSource src).drop pos.val) =
        some (tags.specOpening kind, width.val) := ho.symm
    obtain ⟨lo, hi⟩ := Spec.PHP.opening_progress hit
    rw [List.length_drop, len] at hi
    have bound : pos.val + width.val ≤ src.length := by scalar_tac
    cases kind
    all_goals
      step as ⟨stop, hs⟩
      simp [specToken, specKind, tags.specOpening, located, hs]

theorem next_outside_progress (src : Slice U8) (pos : Usize) (h : pos.val < src.length) :
    next_outside src pos ⦃ r => pos.val < r.stop.val ∧ r.stop.val ≤ src.length ⦄ := by
  apply WP.spec_mono (next_outside_spec src pos)
  intro r hr
  have hp : pos.val < (specSource src).length := by simpa [specSource]
  have ne : (specSource src).drop pos.val ≠ [] := by
    rw [List.drop_eq_getElem_cons hp]
    exact List.cons_ne_nil _ _
  have bounds := Spec.PHP.Initial.nextOutside_bounds ne pos.val
  rw [← hr, List.length_drop, Nat.add_sub_of_le hp.le] at bounds
  simpa [specToken, specSource] using bounds

theorem next_outside_eof (src : Slice U8) (pos : Usize) :
    next_outside src pos ⦃ r => specKind r.kind = .eof ↔ src.length ≤ pos.val ⦄ := by
  apply WP.spec_mono (next_outside_spec src pos)
  intro r hr
  have he := Spec.PHP.Initial.nextOutside_eof ((specSource src).drop pos.val) pos.val
  rw [← hr] at he
  simpa [specToken, specSource] using he

end seedbed_php.initial
