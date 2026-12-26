import Proofs.CheckBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def wordList (word : Slice U8) : List Nat := word.val.map (fun b => b.val)

theorem bytesIn_length (src : List Nat) (a b : Nat) :
    (Spec.Check.bytesIn src a b).length = b - a := by
  unfold Spec.Check.bytesIn
  simp only [List.length_take, List.length_drop, List.length_append, List.length_replicate]
  scalar_tac

theorem text_is_loop_eq (source : Slice U8) (i : Usize) (word : Slice U8) :
    ∀ (n : Nat) (offset : Usize), word.val.length - offset.val = n →
    offset.val ≤ word.val.length → i.val + word.val.length ≤ source.val.length →
    check.text_is_loop source i word offset ⦃ r =>
      r = (Spec.Check.bytesIn (parser.specSrc source) (i.val + offset.val)
        (i.val + word.val.length) == (wordList word).drop offset.val) ⦄ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro offset hn ho hi
  unfold check.text_is_loop
  dsimp only
  split
  next hlt =>
    have hlt' : offset.val < word.val.length := by simpa [Slice.len] using hlt
    step as ⟨i2, hi2⟩
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    have hb1' : b1.val = Spec.Check.byteAt (parser.specSrc source) (i.val + offset.val) := by
      have h' : i2.val < source.val.length := by scalar_tac
      rw [byteAt_eq, hb1, ← hi2, List.getElem!_eq_getElem?_getD]
      simp [List.getElem?_eq_getElem h']
    have hb2' : b2.val = (wordList word)[offset.val]'(by simp [wordList]; scalar_tac) := by
      rw [hb2]
      simp [wordList]
    rw [bytesIn_cons _ _ _ (by scalar_tac)]
    have hd : (wordList word).drop offset.val =
        (wordList word)[offset.val]'(by simp [wordList]; scalar_tac) ::
          (wordList word).drop (offset.val + 1) := by
      rw [List.drop_eq_getElem_cons]
    rw [hd, List.cons_beq_cons, ← hb2', ← hb1']
    split
    next hne =>
      have hne' : ¬ b1.val = b2.val := by
        intro e
        have : b1 = b2 := UScalar.eq_of_val_eq e
        simp [this] at hne
      simp [hne']
    next heq =>
      have heq' : b1.val = b2.val := by simpa using heq
      simp only [heq', beq_self_eq_true, Bool.true_and]
      step as ⟨offset1, ho1⟩
      have := ih (word.val.length - offset1.val) (by scalar_tac) offset1 rfl (by scalar_tac) hi
      refine WP.spec_mono this ?_
      intro r hr
      rw [hr, ho1]
      have e : i.val + (offset.val + 1) = i.val + offset.val + 1 := by scalar_tac
      rw [e]
  next hge =>
    have hge' : word.val.length ≤ offset.val := by simpa [Slice.len] using hge
    simp only [WP.spec_ok]
    rw [bytesIn_of_le _ _ _ (by scalar_tac), List.drop_eq_nil_of_le (by simp [wordList]; scalar_tac)]
    rfl

@[step]
theorem text_is_eq (source : Slice U8) (range : text.TextRange) (word : Slice U8) :
    check.text_is source range word ⦃ r =>
      r = Spec.Check.textIs (parser.specSrc source) (parser.specSpan range) (wordList word) ⦄ := by
  unfold check.text_is
  dsimp only
  have hl : (parser.specSrc source).length = source.val.length := by simp [parser.specSrc]
  split
  next h1 =>
    have h1' : range.end.val < range.start.val := by scalar_tac
    have : ¬ range.start.val ≤ range.end.val := by scalar_tac
    simp [Spec.Check.textIs, parser.specSpan, this]
  next h1 =>
    split
    next h2 =>
      have h2' : source.val.length < range.end.val := by simpa [Slice.len] using h2
      have : ¬ range.end.val ≤ (parser.specSrc source).length := by scalar_tac
      simp [Spec.Check.textIs, parser.specSpan, this]
    next h2 =>
      have h1' : range.start.val ≤ range.end.val := by scalar_tac
      have h2' : range.end.val ≤ source.val.length := by simpa [Slice.len] using h2
      step as ⟨i1, hi1⟩
      split
      next h3 =>
        have h3' : i1.val ≠ (wordList word).length := by
          intro e
          have e2 : i1 = word.len := UScalar.eq_of_val_eq (by simpa [Slice.len, wordList] using e)
          simp [e2] at h3
        have hne : Spec.Check.bytesIn (parser.specSrc source) range.start.val range.end.val ≠
            wordList word := by
          intro e
          apply h3'
          rw [← e, bytesIn_length]
          scalar_tac
        simp [Spec.Check.textIs, parser.specSpan, hne, h1', hl, h2']
      next h3 =>
        have h3' : i1.val = (wordList word).length := by
          have e2 : i1.val = (word.val.length) := by simpa using h3
          simpa [wordList] using e2
        have hw : range.start.val + word.val.length = range.end.val := by
          simp only [wordList, List.length_map] at h3'
          scalar_tac
        have := text_is_loop_eq source range.start word (word.val.length - 0) 0#usize rfl
          (by scalar_tac) (by scalar_tac)
        refine WP.spec_mono this ?_
        intro r hr
        rw [hr]
        simp [Spec.Check.textIs, parser.specSpan, h1', hl, h2', hw]

theorem all_ascii_loop_eq (source : Slice U8) (e : Usize) :
    ∀ (n : Nat) (pos : Usize), e.val - pos.val = n →
    check.all_ascii_loop source e pos ⦃ r =>
      r = (Spec.Check.bytesIn (parser.specSrc source) pos.val e.val).all Spec.Check.isAscii ⦄ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro pos hn
  unfold check.all_ascii_loop
  split
  next hlt =>
    dsimp only
    split
    next hin =>
      step with byte_at_eq source pos as ⟨b, hb⟩
      rw [bytesIn_cons _ _ _ (by scalar_tac), List.all_cons, ← hb]
      split
      next hge =>
        have : ¬ b.val < 128 := by scalar_tac
        simp [Spec.Check.isAscii, this]
      next hlt2 =>
        have : b.val < 128 := by scalar_tac
        simp only [Spec.Check.isAscii, this, decide_true, Bool.true_and]
        step as ⟨pos1, hpos1⟩
        have := ih (e.val - pos1.val) (by scalar_tac) pos1 rfl
        refine WP.spec_mono this ?_
        intro r hr
        rw [hr, hpos1]
    next hout =>
      have h : (parser.specSrc source).length ≤ pos.val := by
        simp only [parser.specSrc, List.length_map]
        scalar_tac
      rw [WP.spec_ok, padded_ascii _ _ _ h]
  next hge =>
    simp only [WP.spec_ok]
    rw [bytesIn_of_le _ _ _ (by scalar_tac)]
    rfl

theorem all_ascii_eq (source : Slice U8) (start e : Usize) :
    check.all_ascii source start e ⦃ r =>
      r = (Spec.Check.bytesIn (parser.specSrc source) start.val e.val).all Spec.Check.isAscii ⦄ := by
  unfold check.all_ascii
  exact all_ascii_loop_eq source e _ start rfl

end seedbed_python.checkpass
