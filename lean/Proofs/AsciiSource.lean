import Proofs.Parser.Bridge
import Spec.ConstantName
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

private theorem ascii_tail_false (src : List Nat) (ascii : ∀ i, src.getD i 0 < 128)
    (start stop : Nat) (word : List Nat) (wide : word.length < stop - start) :
    Spec.constantTail src stop start word = false := by
  induction word generalizing start with
  | nil =>
    simp only [List.length_nil] at wide
    simp [Spec.constantTail, show start ≠ stop by scalar_tac]
  | cons b bs ih =>
    simp only [List.length_cons] at wide
    have tail := ih (start + 1) (by scalar_tac)
    simp only [Spec.constantTail, Spec.constantLetter, ascii start, ↓reduceIte, tail, Bool.and_false]

private theorem ascii_word_false (src : List Nat) (ascii : ∀ i, src.getD i 0 < 128)
    (start stop : Nat) (word : List Nat) : Spec.constantWord src start stop word = false := by
  by_cases wide : word.length < stop - start
  · simp [Spec.constantWord, ascii_tail_false src ascii start stop word wide]
  · simp [Spec.constantWord, wide]

private theorem ascii_source_loop_eq (source : Slice U8) (pos : Usize) (clean : Bool) :
    check.ascii_source_loop source pos clean ⦃ r => r = true → clean = true ∧
      ∀ i : Nat, pos.val ≤ i → (parser.specSrc source).getD i 0 < 128 ⦄ := by
  unfold check.ascii_source_loop
  dsimp only
  split
  next inside =>
    step as ⟨byte, hb⟩
    step as ⟨j, hj⟩
    refine WP.spec_mono (ascii_source_loop_eq source j (clean && (byte < 128#u8))) ?_
    intro r hr yes
    obtain ⟨both, rest⟩ := hr yes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both
    obtain ⟨prior, small⟩ := both
    refine ⟨prior, fun i hle => ?_⟩
    by_cases atPos : i = pos.val
    · subst i
      have low : byte.val < 128 := by scalar_tac
      have here : pos.val < source.val.length := by scalar_tac
      rw [hb] at low
      simpa [parser.specSrc, List.getD_eq_getElem?_getD, here] using low
    · exact rest i (by scalar_tac)
  next outside =>
    rw [WP.spec_ok]
    refine fun yes => ⟨yes, fun i hle => ?_⟩
    have past : source.val.length ≤ i := by scalar_tac
    simp [parser.specSrc, List.getD_eq_getElem?_getD, List.getElem?_eq_none past]
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem ascii_source_eq (source : Slice U8) :
    check.ascii_source source ⦃ b => b = true → ∀ start stop : Nat,
      Spec.constantName (parser.specSrc source) start stop = false ⦄ := by
  unfold check.ascii_source
  apply WP.spec_mono (ascii_source_loop_eq source 0#usize true)
  intro b h yes start stop
  have ascii (i : Nat) := (h yes).2 i (Nat.zero_le i)
  simp only [Spec.constantName, ascii_word_false _ ascii, Bool.false_or]

end seedbed_python.checkpass
