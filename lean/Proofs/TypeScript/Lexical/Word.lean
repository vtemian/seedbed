import Proofs.TypeScript.Lexical.Token
import Spec.TypeScript.Lexical.Scan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

theorem word_is_loop_spec (src word : Slice U8) (start index : Usize)
    (h : start.val + word.length ≤ src.length) (hi : index.val ≤ word.length) :
    word_is_loop src start word index ⦃ b =>
      b = ((src.val.drop (start.val + index.val)).take (word.length - index.val) ==
        word.val.drop index.val) ⦄ := by
  unfold word_is_loop
  dsimp only
  split
  next hlt =>
    step as ⟨i1, hi1⟩
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    have hk : start.val + index.val < src.val.length := by scalar_tac
    have hw : index.val < word.val.length := by scalar_tac
    have hd : List.drop (start.val + index.val) src.val =
        b1 :: List.drop (start.val + index.val + 1) src.val := by
      rw [List.drop_eq_getElem_cons hk, hb1]
      simp only [hi1]
    have hm : word.length - index.val = (word.length - (index.val + 1)) + 1 := by scalar_tac
    have hd2 : List.drop index.val word.val = b2 :: List.drop (index.val + 1) word.val := by
      rw [List.drop_eq_getElem_cons hw, hb2]
    rw [hd, hm, hd2, List.take_succ_cons, List.cons_beq_cons]
    split
    next hne =>
      simp only [WP.spec_ok]
      simp only [bne_iff_ne, ne_eq] at hne
      simp [hne]
    next heq =>
      step as ⟨index1, hindex1⟩
      apply WP.spec_mono (word_is_loop_spec src word start index1 h (by scalar_tac))
      intro b hb
      rw [hb, hindex1]
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      simp [heq, Nat.add_assoc]
  next hge =>
    simp only [WP.spec_ok]
    have : index.val = word.val.length := by scalar_tac
    simp [this]
termination_by word.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem word_is_spec (src word : Slice U8) (start stop : Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ src.length) :
    word_is src start stop word ⦃ r =>
      r = (Span.bytes ⟨start.val, stop.val⟩ (specSource src) == specSource word) ⦄ := by
  have hmap : Span.bytes ⟨start.val, stop.val⟩ (specSource src) =
      ((src.val.drop start.val).take (stop.val - start.val)).map (·.val) := by
    simp [Span.bytes, specSource, List.map_drop, List.map_take]
  have hinj : ∀ l1 l2 : List U8, (l1.map (·.val) == l2.map (·.val)) = (l1 == l2) := by
    intro l1 l2
    apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq]
    exact (List.map_injective_iff.2 (fun x y h => UScalar.eq_of_val_eq h)).eq_iff
  rw [hmap, specSource, hinj]
  unfold word_is
  step as ⟨i, hi⟩
  split
  next hne =>
    simp only [WP.spec_ok]
    symm
    rw [beq_eq_false_iff_ne]
    intro heq
    have hl := congrArg List.length heq
    simp only [List.length_take, List.length_drop] at hl
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne
    scalar_tac
  next heq =>
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
    apply WP.spec_mono (word_is_loop_spec src word start 0#usize (by scalar_tac) (by simp))
    intro b hb
    rw [hb]
    have : stop.val - start.val = word.length := by scalar_tac
    simp [this]

@[step]
theorem word_kind_spec (src : Slice U8) (start stop : Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ src.length) :
    word_kind src start stop ⦃ r =>
      specTokenKind r = Initial.wordKind (Span.bytes ⟨start.val, stop.val⟩ (specSource src)) ⦄ := by
  unfold word_kind Initial.wordKind
  step as ⟨s0, hs0⟩
  step as ⟨b0, hb0⟩
  have hw0 : specSource s0 = Initial.ascii "const" := by simp [specSource, hs0]; rfl
  simp only [hb0, hw0, beq_iff_eq]
  split
  · simp [specTokenKind]
  step as ⟨s1, hs1⟩
  step as ⟨b1, hb1⟩
  have hw1 : specSource s1 = Initial.ascii "if" := by simp [specSource, hs1]; rfl
  simp only [hb1, hw1, beq_iff_eq]
  split
  · simp [specTokenKind]
  step as ⟨s2, hs2⟩
  step as ⟨b2, hb2⟩
  have hw2 : specSource s2 = Initial.ascii "number" := by simp [specSource, hs2]; rfl
  simp only [hb2, hw2, beq_iff_eq]
  split
  · simp [specTokenKind]
  · simp [specTokenKind]

end seedbed_typescript.scanner
