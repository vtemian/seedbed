import Proofs.TypeScript.Parser.FullFileText
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_text

open Spec.TypeScript

def adjusted (folded : Bool) (x : Nat) : Nat :=
  if folded then if 65 ≤ x && x ≤ 90 then x + 32 else x else x

@[step]
theorem lower_spec (n : U32) (f : Bool) :
    lower n f ⦃ m => m.val = adjusted f n.val ⦄ := by
  cases f <;> simp only [lower, adjusted, Bool.false_eq_true, ↓reduceIte]
  · simp
  split_ifs <;> simp <;> first | scalar_tac | (step; scalar_tac)

private theorem word_loop_spec (xs : Slice Glyph) (key : Slice U8) (folded : Bool) (i : Usize)
    (hlen : xs.val.length = key.val.length) :
    word_loop xs key folded i ⦃ b =>
      b = true ↔ ((codes xs).drop i.val).map (adjusted folded) =
        ((specSource key).drop i.val).map (adjusted folded) ⦄ := by
  unfold word_loop
  dsimp only
  split
  · have hi : i.val < key.val.length := by scalar_tac
    have hj : i.val < xs.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    simp only [lift, Std.bind_ok]
    step as ⟨b, hb⟩
    rw [core.convert.num.FromU32U8.from_val_eq] at hb
    have parts : ((codes xs).drop i.val).map (adjusted folded) =
          ((specSource key).drop i.val).map (adjusted folded) ↔
        a.val = b.val ∧ ((codes xs).drop (i.val + 1)).map (adjusted folded) =
          ((specSource key).drop (i.val + 1)).map (adjusted folded) := by
      simp only [codes, letters, specSource, ← List.map_drop,
        List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj,
        List.map_cons, List.cons.injEq, Glyph.view, ha, hb, hx, hk]
    rw [parts]
    split
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h
      have := h.1
      scalar_tac
    · have eq : a.val = b.val := by scalar_tac
      step as ⟨j, hj'⟩
      simp only [eq, true_and, ← hj']
      exact word_loop_spec xs key folded j hlen
  · have hk : key.val.length ≤ i.val := by scalar_tac
    have hx : xs.val.length ≤ i.val := by scalar_tac
    simp [codes, letters, specSource, ← List.map_drop, List.drop_eq_nil_of_le hk,
      List.drop_eq_nil_of_le hx]
termination_by key.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem word_spec (xs : Slice Glyph) (key : Slice U8) (folded : Bool) :
    word xs key folded ⦃ b =>
      b = ((codes xs).map (adjusted folded) == (specSource key).map (adjusted folded)) ⦄ := by
  unfold word
  dsimp only
  split
  · rw [WP.spec_ok, Bool.eq_iff_iff, beq_iff_eq]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have eq := congrArg List.length h
    simp only [List.length_map, codes, letters, specSource] at eq
    scalar_tac
  apply WP.spec_mono (word_loop_spec xs key folded _ (by scalar_tac))
  intro b hit
  apply Bool.eq_iff_iff.mpr
  simpa using hit

@[step]
theorem prefix_spec (xs : Slice Glyph) (key : Slice U8) (folded : Bool) :
    file_text.«prefix» xs key folded ⦃ b =>
      b = (((codes xs).take key.val.length).map (adjusted folded) ==
        (specSource key).map (adjusted folded)) ⦄ := by
  unfold file_text.«prefix»
  dsimp only
  split
  · rw [WP.spec_ok, Bool.eq_iff_iff, beq_iff_eq]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have eq := congrArg List.length h
    simp only [List.length_map, List.length_take, codes, letters, specSource] at eq
    scalar_tac
  step as ⟨ys, eq, _⟩
  apply WP.spec_mono (word_spec ys key folded)
  intro b hit
  simpa [codes, letters, eq, List.slice, List.map_take] using hit

theorem adjusted_false (xs : List Nat) : xs.map (adjusted false) = xs := by
  induction xs <;> simp_all [adjusted]

end seedbed_typescript.parser.full.file_text
