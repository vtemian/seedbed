import Proofs.PHP.Names
import Proofs.PHP.Words
import Spec.PHP.Full.Words
open Aeneas Aeneas.Std Result

namespace seedbed_php.word

open Spec.PHP.Full

@[step]
theorem finish_spec (src : Slice U8) (pos : Usize) (kind : U16) :
    finish src pos kind ⦃ r =>
      (r.1.val, r.2.val) = Word.finish kind.val pos.val ((specSource src).drop pos.val) ⦄ := by
  unfold finish Word.finish
  split
  · exact lookahead.after_yield_spec src pos
  · step as ⟨id, h⟩
    exact h
  · rename_i _ ny ne
    have hy : kind.val ≠ 281 := fun h => ny (UScalar.eq_of_val_eq h)
    have he : kind.val ≠ 339 := fun h => ne (UScalar.eq_of_val_eq h)
    rw [ite_eq_right hy, ite_eq_right he]
    exact keyword.after_visibility_spec src pos kind

@[step]
theorem classify_spec (src : Slice U8) (pos : Usize) (n : name.Name)
    (lo : pos.val < n.stop.val) (hi : n.stop.val ≤ src.length) :
    classify src pos n ⦃ r =>
      (r.1.val, r.2.val) = Word.classify (specSource src) pos.val (name.specName n) ⦄ := by
  unfold classify Word.classify name.specName
  cases n.shape <;> simp only [WP.spec_ok]
  case Simple =>
    step as ⟨s, hs, _⟩
    step as ⟨id, hi⟩
    have eq : specSource s = ((specSource src).drop pos.val).take (n.stop.val - pos.val) := by
      simp only [specSource, hs, List.slice, List.map_take, List.map_drop]
    rw [← eq, ← hi]
    exact finish_spec src n.stop id
  all_goals rfl

@[step]
theorem read_word_spec (src : Slice U8) (pos : Usize) (property : Bool) :
    read_word src pos property ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = Word.read (specSource src) pos.val property ⦄ := by
  unfold read_word Word.read
  cases property
  case' true =>
    simp only [ite_true]
    step as ⟨o, h⟩
    rw [← h]
    cases o
    case some => simp
    simp only [Option.map_none]
  case' false => simp only [Bool.false_eq_true, ite_false]
  all_goals
    step as ⟨o, hn⟩
    rw [← hn]
    cases o with
    | none => simp
    | some n =>
      obtain ⟨lo, hi⟩ := Name.progress (n := name.specName n) hn.symm
      have bound : n.stop.val ≤ src.length := by simpa [specSource, name.specName] using hi
      step with classify_spec src pos n lo bound as ⟨p, hp⟩
      simp [hp]

theorem read_word_progress (src : Slice U8) (pos : Usize) (property : Bool) :
    read_word src pos property ⦃ r => ∀ p, r = some p →
      pos.val < p.2.val ∧ p.2.val ≤ src.length ⦄ := by
  apply WP.spec_mono (read_word_spec src pos property)
  rintro _ h p rfl
  have bounds := Word.progress (out := (p.1.val, p.2.val)) h.symm
  simpa [specSource] using bounds

end seedbed_php.word
