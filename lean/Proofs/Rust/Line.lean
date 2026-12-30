import Proofs.Rust.Source
import Spec.Rust.Line
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem normalizedByte_single {src : Source} {pos : Nat} {b : ByteStep}
    (h : normalizedByte src pos = some b) (hn : b.value ≠ 10) :
    b.next = pos + 1 := by
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
  split at he <;> cases he
  · exact False.elim (hn rfl)
  · rfl

theorem lineEnd_step (src : Source) (pos : Nat) (doc : Bool) :
    lineEnd src pos doc =
      match normalizedByte src pos with
      | none => .ok pos
      | some b =>
        if b.value = 10 then .ok pos
        else if doc ∧ b.value = 13 then .error pos
        else lineEnd src b.next doc := by
  unfold lineEnd
  rw [normalizedByte_stream]
  cases h : normalizedByte src pos with
  | none => simp
  | some b =>
    dsimp only
    by_cases hn : b.value = 10
    · simp [hn]
    rw [normalizedByte_single h hn]
    by_cases hc : b.value = 13 <;> cases doc <;>
      simp [hn, hc, Nat.add_assoc, Nat.add_comm 1]

inductive LineBoundary (src : Source) (doc : Bool) : Nat → Except Nat Nat → Prop
  | eof {pos} (h : normalizedByte src pos = none) : LineBoundary src doc pos (.ok pos)
  | lf {pos b} (h : normalizedByte src pos = some b) (hl : b.value = 10) :
      LineBoundary src doc pos (.ok pos)
  | cr {pos b} (h : normalizedByte src pos = some b) (hc : doc = true ∧ b.value = 13) :
      LineBoundary src doc pos (.error pos)
  | more {pos b result} (h : normalizedByte src pos = some b)
      (hl : b.value ≠ 10) (hc : ¬(doc = true ∧ b.value = 13))
      (rest : LineBoundary src doc b.next result) : LineBoundary src doc pos result

theorem lineEnd_boundary (src : Source) (pos : Nat) (doc : Bool) :
    LineBoundary src doc pos (lineEnd src pos doc) := by
  rw [lineEnd_step]
  cases h : normalizedByte src pos with
  | none => exact .eof h
  | some b =>
    dsimp only
    split
    next hl => exact .lf h hl
    next hl =>
      split
      next hc => exact .cr h hc
      next hc =>
        obtain ⟨_, _⟩ := normalizedByte_progress h
        exact .more h hl hc (lineEnd_boundary src b.next doc)
termination_by src.length - pos
decreasing_by scalar_tac

theorem lineEnd_iff {src : Source} {pos : Nat} {doc : Bool} {result : Except Nat Nat} :
    lineEnd src pos doc = result ↔ LineBoundary src doc pos result := by
  refine ⟨fun h => h ▸ lineEnd_boundary _ _ _, fun h => ?_⟩
  induction h with
  | eof he => rw [lineEnd_step, he]
  | lf h hl => rw [lineEnd_step, h]; simp [hl]
  | cr h hc => rw [lineEnd_step, h]; simp [hc.1, hc.2]
  | more h hl hc _ ih =>
    rw [lineEnd_step, h]
    dsimp only
    rw [ite_eq_right hl, ite_eq_right hc, ih]

theorem LineBoundary.bounds {src : Source} {pos : Nat} {doc : Bool} {result : Except Nat Nat}
    (h : LineBoundary src doc pos result) (hp : pos ≤ src.length) :
    match result with
    | .ok stop => pos ≤ stop ∧ stop ≤ src.length
    | .error i => doc = true ∧ pos ≤ i ∧ i < src.length := by
  induction h with
  | eof | lf => exact ⟨Nat.le_refl _, hp⟩
  | cr h hc =>
    obtain ⟨lo, hi⟩ := normalizedByte_progress h
    exact ⟨hc.1, Nat.le_refl _, Nat.lt_of_lt_of_le lo hi⟩
  | @more _ _ result h _ _ _ ih =>
    obtain ⟨lo, hi⟩ := normalizedByte_progress h
    specialize ih hi
    cases result <;> dsimp only at * <;> grind

end Spec.Rust

namespace seedbed_rust.line

open Spec.Rust

theorem line_end_loop_spec (src : Slice U8) (pos : Usize) (doc : Bool) :
    line_end_loop pos src doc ⦃ r => input.specStart r = lineEnd (specSource src) pos.val doc ⦄ := by
  unfold line_end_loop
  step as ⟨entry, he⟩
  rw [lineEnd_step, ← he]
  cases entry with
  | none => simp [input.specStart]
  | some b =>
    have hr : normalizedByte (specSource src) pos.val = some (specByteStep b) := he.symm
    obtain ⟨lo, hi⟩ := normalizedByte_progress hr
    have eq : ∀ a c : U8, a = c ↔ a.val = c.val :=
      fun _ _ => ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [Option.map_some, specByteStep]
    have ih := line_end_loop_spec src b.next doc
    cases doc <;> simp [eq]
    all_goals repeat' split
    all_goals first | exact ih | simp [input.specStart]
termination_by (specSource src).length - pos.val
decreasing_by
  simp only [specByteStep] at lo hi
  scalar_tac

@[step]
theorem line_end_spec (src : Slice U8) (pos : Usize) (doc : Bool) :
    line_end src pos doc ⦃ r => input.specStart r = lineEnd (specSource src) pos.val doc ⦄ :=
  line_end_loop_spec src pos doc

end seedbed_rust.line
