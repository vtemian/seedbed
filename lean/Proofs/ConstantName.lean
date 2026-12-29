import Spec.ConstantName
import Proofs.Lexical.Decode
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.name

open parser

private theorem constant_guard (code : U32) (xs : List Nat) (test : Result Bool)
    (yes : U8) (rest : Result U8) (n : Nat)
    (h : test = ok (decide (code.val ∈ xs))) (tail : rest ⦃ r => r.val = n ⦄) :
    (do let b ← test
        if b then ok yes else rest) ⦃ r => r.val = if code.val ∈ xs then yes.val else n ⦄ := by
  rw [h, bind_ok]
  by_cases hit : code.val ∈ xs
  · simp [hit]
  · simpa only [hit, decide_false, Bool.false_eq_true, ↓reduceIte] using tail

macro "scalar_arm " code:ident : tactic => `(tactic|
  (apply constant_guard $code
   · split
     all_goals try rfl
     have eq (a b : U32) : a = b ↔ a.val = b.val :=
       ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
     simp only [eq] at *
     congr 1
     rw [eq_comm, decide_eq_false_iff_not]
     simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
     repeat' constructor
     all_goals assumption))

theorem constant_scalar_eq (code : U32) (first : U8) :
    constant_scalar code first ⦃ r => r.val = Spec.constantScalar code.val first.val ⦄ := by
  unfold constant_scalar Spec.constantScalar
  iterate 8 scalar_arm code
  exact conversion_scalar_eq code first

theorem constant_letter_eq (source : Slice U8) (start : Usize) :
    constant_letter source start ⦃ r =>
      (r.1.val, r.2.val) = Spec.constantLetter (specSrc source) start.val ⦄ := by
  unfold constant_letter
  step with byte_at_getD as ⟨first, hf⟩
  split
  · have hlt : first.val < 128 := by scalar_tac
    simp only [Spec.constantLetter, ← hf, hlt, ↓reduceIte]
    simp
  · have high : 128 ≤ first.val := by scalar_tac
    have hp := lt_of_getD source start.val (by rw [← hf]; scalar_tac)
    have hb : 128 ≤ (source.val[start.val]!).val := by
      rw [← specSrc_getD source start.val hp, ← hf]
      exact high
    step with decode_spec_eq source start hp hb as ⟨o, ho⟩
    simp only [Spec.constantLetter, ← hf, Nat.not_lt.mpr high, ↓reduceIte, ← ho]
    rcases o with _ | ⟨code, width⟩
    · simp
    · step with constant_scalar_eq code first as ⟨b, hb⟩
      simp [hb]

theorem constant_word_loop_eq (source word : Slice U8) (stop index pos : Usize) :
    constant_word_loop source stop word index pos ⦃ b =>
      b = Spec.constantTail (specSrc source) stop.val pos.val ((specSrc word).drop index.val) ⦄ := by
  unfold constant_word_loop
  dsimp only
  split
  next hlt =>
    step with constant_letter_eq source pos as ⟨letter, width, hp⟩
    step as ⟨b, hb⟩
    have hd : (specSrc word).drop index.val = b.val :: (specSrc word).drop (index.val + 1) := by
      simp only [specSrc, ← List.map_drop]
      rw [List.drop_eq_getElem_cons (show index.val < word.val.length by scalar_tac), hb]
      rfl
    simp only [hd, Spec.constantTail, ← hp]
    split
    next hne =>
      have ne : letter.val ≠ b.val := fun h => (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq h)
      simp [ne]
    next heq =>
      have eq : letter.val = b.val := by simpa using heq
      split
      next hge =>
        have ge : ¬ pos.val < stop.val := by scalar_tac
        simp [ge]
      next hlt' =>
        step as ⟨remaining, hr⟩
        split
        next hwide =>
          have gt : ¬ width.val ≤ stop.val - pos.val := by scalar_tac
          simp [gt]
        next hfit =>
          step as ⟨nextPos, hpos⟩
          step as ⟨nextIndex, hi⟩
          have lt : pos.val < stop.val := by scalar_tac
          have le : width.val ≤ stop.val - pos.val := by scalar_tac
          apply WP.spec_mono (constant_word_loop_eq source word stop nextIndex nextPos)
          intro b hb
          simp [hb, hpos, hi, eq, lt, le]
  next hge =>
    rw [List.drop_eq_nil_of_le (by simp only [specSrc, List.length_map]; scalar_tac)]
    simp only [Spec.constantTail, WP.spec_ok]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
termination_by word.length - index.val
decreasing_by scalar_decr_tac

theorem constant_word_eq (source word : Slice U8) (start stop : Usize) :
    constant_word source start stop word ⦃ b =>
      b = Spec.constantWord (specSrc source) start.val stop.val (specSrc word) ⦄ := by
  unfold constant_word Spec.constantWord
  have len : (specSrc word).length = word.length := by simp [specSrc]
  rw [len]
  split
  · have h : ¬ word.length < stop.val - start.val := by scalar_tac
    simp [h]
  · step as ⟨diff, hd⟩
    split
    · have h : ¬ word.length < stop.val - start.val := by scalar_tac
      simp [h]
    · have h : word.length < stop.val - start.val := by scalar_tac
      simpa [h] using constant_word_loop_eq source word stop 0#usize start

theorem constant_name_eq (source : Slice U8) (start stop : Usize) :
    constant_name source start stop ⦃ b =>
      b = Spec.constantName (specSrc source) start.val stop.val ⦄ := by
  unfold constant_name Spec.constantName
  step as ⟨s0, hname⟩
  step with constant_word_eq source s0 start stop as ⟨n, hn⟩
  rw [hname] at hn
  have h : n = Spec.constantWord (specSrc source) start.val stop.val [78, 111, 110, 101] := hn
  rw [← h]
  split
  next hit => simp [hit]
  next miss =>
    step as ⟨yes, hyes⟩
    step with constant_word_eq source yes start stop as ⟨t, ht⟩
    rw [hyes] at ht
    have h : t = Spec.constantWord (specSrc source) start.val stop.val [84, 114, 117, 101] := ht
    rw [← h]
    split
    next hit => simp [hit]
    next miss' =>
      step as ⟨no, hno⟩
      have hn : n = false := by simpa using miss
      have ht : t = false := by simpa using miss'
      simp only [hn, ht, Bool.false_or]
      rw [hno]
      exact constant_word_eq source _ start stop

end seedbed_python.lexer.name
