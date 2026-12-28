import Proofs.Parser.Bridge
import Proofs.ConstantName
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

private def PlainAt (src : List Nat) (i : Nat) : Prop :=
  (Spec.constantLetter src i).1 < 128 → src.getD i 0 < 128

private def PlainSpan (source : Slice U8) (start stop : Usize) : Prop :=
  ∀ i, start.val ≤ i → i < stop.val → PlainAt (parser.specSrc source) i

private theorem ascii_tail_false (src : List Nat) (plain : ∀ i, PlainAt src i)
    (start stop : Nat) (word : List Nat) (ascii : word.all (fun b => b < 128) = true)
    (wide : word.length < stop - start) :
    Spec.constantTail src stop start word = false := by
  induction word generalizing start with
  | nil =>
    simp only [List.length_nil] at wide
    simp [Spec.constantTail, show start ≠ stop by scalar_tac]
  | cons b bs ih =>
    simp only [List.length_cons] at wide
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ascii
    by_cases hit : (Spec.constantLetter src start).1 = b
    · have low := plain start (by rw [hit]; exact ascii.1)
      have tail := ih (start + 1) ascii.2 (by scalar_tac)
      simp only [Spec.constantTail, Spec.constantLetter, low, ↓reduceIte, tail, Bool.and_false]
    · simp [Spec.constantTail, hit]

private theorem ascii_word_false (src : List Nat) (plain : ∀ i, PlainAt src i)
    (start stop : Nat) (word : List Nat) (ascii : word.all (fun b => b < 128) = true) :
    Spec.constantWord src start stop word = false := by
  by_cases wide : word.length < stop - start
  · simp [Spec.constantWord, ascii_tail_false src plain start stop word ascii wide]
  · simp [Spec.constantWord, wide]

private theorem plain_of_ascii (source : Slice U8) (pos : Usize) (byte : U8)
    (here : pos.val < source.val.length) (hb : byte = source.val[pos.val])
    (low : byte.val < 128) : PlainAt (parser.specSrc source) pos.val := by
  intro _
  rw [hb] at low
  simpa [parser.specSrc, List.getD_eq_getElem?_getD, here] using low

private theorem span_cons (source : Slice U8) (pos j stop : Usize) (hj : j.val = pos.val + 1)
    (head : PlainAt (parser.specSrc source) pos.val) (tail : PlainSpan source j stop) :
    PlainSpan source pos stop := by
  intro i hle hlt
  by_cases atPos : i = pos.val
  · exact atPos.symm ▸ head
  · exact tail i (by scalar_tac) hlt

private theorem ascii_span_loop_eq (source : Slice U8) (stop pos : Usize) (clean : Bool)
    (bound : stop.val ≤ source.length) :
    check.ascii_span_loop source stop pos clean ⦃ r => r = true → clean = true ∧
      PlainSpan source pos stop ⦄ := by
  unfold check.ascii_span_loop
  split
  next inside =>
    step as ⟨byte, hb⟩
    step as ⟨j, hj⟩
    refine WP.spec_mono (ascii_span_loop_eq source stop j _ bound) ?_
    intro r hr yes
    obtain ⟨both, rest⟩ := hr yes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both
    obtain ⟨prior, small⟩ := both
    exact ⟨prior, span_cons source pos j stop hj
      (plain_of_ascii source pos byte (by scalar_tac) hb (by scalar_tac)) rest⟩
  next outside =>
    rw [WP.spec_ok]
    exact fun yes => ⟨yes, fun i hle hlt => by scalar_tac⟩
termination_by stop.val - pos.val
decreasing_by scalar_decr_tac

private theorem ascii_span_eq (source : Slice U8) (start stop : Usize) :
    check.ascii_span source start stop ⦃ b => b = true → PlainSpan source start stop ⦄ := by
  unfold check.ascii_span
  dsimp only
  split
  · simp
  split
  · simp
  refine WP.spec_mono (ascii_span_loop_eq source stop start true (by scalar_tac)) ?_
  exact fun _ h yes => (h yes).2

private theorem no_alias_span_loop_eq (source : Slice U8) (stop pos : Usize)
    (bound : stop.val ≤ source.length) :
    check.no_alias_span_loop source stop pos ⦃ r => r = true → PlainSpan source pos stop ⦄ := by
  unfold check.no_alias_span_loop
  split
  next inside =>
    step as ⟨byte, hb⟩
    have advance (head : PlainAt (parser.specSrc source) pos.val) :
        (do let j ← pos + 1#usize
            check.no_alias_span_loop source stop j) ⦃ r => r = true → PlainSpan source pos stop ⦄ := by
      step as ⟨j, hj⟩
      refine WP.spec_mono (no_alias_span_loop_eq source stop j bound) ?_
      exact fun _ h yes => span_cons source pos j stop hj head (h yes)
    split
    · step with lexer.name.constant_letter_eq source pos as ⟨letter, width, hp⟩
      split
      · simp
      apply advance
      intro low
      rw [← hp] at low
      dsimp only at low
      scalar_tac
    · exact advance (plain_of_ascii source pos byte (by scalar_tac) hb (by scalar_tac))
  next outside =>
    rw [WP.spec_ok]
    exact fun _ i hle hlt => by scalar_tac
termination_by stop.val - pos.val
decreasing_by scalar_decr_tac

private theorem no_alias_span_eq (source : Slice U8) (start stop : Usize) :
    check.no_alias_span source start stop ⦃ b => b = true → PlainSpan source start stop ⦄ := by
  unfold check.no_alias_span
  dsimp only
  split
  · simp
  exact no_alias_span_loop_eq source stop start (by scalar_tac)

private theorem alias_window (source : Slice U8) (start remaining : Usize)
    (inside : start.val < source.length) (hr : remaining.val = source.length - start.val) :
    (if remaining > 256#usize then start + 256#usize else ok (Slice.len source))
      ⦃ stop => start.val < stop.val ∧ stop.val ≤ source.length ⦄ := by
  split
  · step as ⟨stop, hs⟩
    exact ⟨by scalar_tac, by scalar_tac⟩
  · rw [WP.spec_ok]
    exact ⟨inside, Nat.le_refl _⟩

private theorem no_alias_loop_eq (source : Slice U8) (start : Usize) :
    check.no_alias_loop source start ⦃ r => r = true →
      ∀ i, start.val ≤ i → PlainAt (parser.specSrc source) i ⦄ := by
  unfold check.no_alias_loop
  dsimp only
  split
  next inside =>
    step as ⟨remaining, hr⟩
    step with alias_window source start remaining inside hr as ⟨stop, progress, bound⟩
    have advance (span : PlainSpan source start stop) :
        check.no_alias_loop source stop ⦃ r => r = true →
          ∀ i, start.val ≤ i → PlainAt (parser.specSrc source) i ⦄ := by
      refine WP.spec_mono (no_alias_loop_eq source stop) ?_
      intro r h yes i hle
      by_cases here : i < stop.val
      · exact span i hle here
      · exact h yes i (Nat.le_of_not_gt here)
    step with ascii_span_eq source start stop as ⟨ascii, ha⟩
    split
    next yes => exact advance (ha yes)
    step with no_alias_span_eq source start stop as ⟨plain, hp⟩
    split
    next yes => exact advance (hp yes)
    simp
  next outside =>
    rw [WP.spec_ok]
    intro _ i hle _
    have past : source.val.length ≤ i := by scalar_tac
    simp [parser.specSrc, List.getD_eq_getElem?_getD, List.getElem?_eq_none past]
termination_by source.length - start.val
decreasing_by scalar_decr_tac

theorem no_alias_eq (source : Slice U8) :
    check.no_alias source ⦃ b => b = true → ∀ start stop : Nat,
      Spec.constantName (parser.specSrc source) start stop = false ⦄ := by
  unfold check.no_alias
  apply WP.spec_mono (no_alias_loop_eq source 0#usize)
  intro b h yes start stop
  have plain (i : Nat) := h yes i (Nat.zero_le i)
  simp only [Spec.constantName, Bool.or_eq_false_iff]
  repeat' first | apply And.intro | exact ascii_word_false _ plain _ _ _ rfl

end seedbed_python.checkpass
