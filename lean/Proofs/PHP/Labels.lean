import Proofs.PHP.Boundaries
import Spec.PHP.Full.Names
open Aeneas Aeneas.Std Result

namespace seedbed_php.label

open Spec.PHP.Full

private def checkByte (digits : Bool) (n : Nat) : Bool :=
  let b := U8.ofNatCore (n % 256) (Nat.mod_lt _ (by decide))
  (label_byte b digits).reducesTo (if digits then Label.part n else Label.start n)

private theorem all_bytes (digits : Bool) : (List.range 256).all (checkByte digits) = true := by
  cases digits <;> decide +kernel

@[step]
theorem label_byte_spec (b : U8) (digits : Bool) :
    label_byte b digits ⦃ r => r = if digits then Label.part b.val else Label.start b.val ⦄ := by
  have lt : b.val < 256 := by scalar_tac
  have h := List.all_eq_true.mp (all_bytes digits) b.val (List.mem_range.mpr lt)
  have eq : U8.ofNatCore (b.val % 256) (Nat.mod_lt _ (by decide)) = b :=
    UScalar.eq_of_val_eq (Nat.mod_eq_of_lt lt)
  unfold checkByte at h
  rw [eq] at h
  dsimp only at h
  generalize label_byte b digits = m at h ⊢
  cases m <;> simp [Result.reducesTo] at h ⊢
  exact h

theorem tail_end_loop_spec (src : Slice U8) (pos : Usize) :
    tail_end_loop src pos ⦃ r => r.val = Label.tailEnd (specSource src) pos.val ⦄ := by
  unfold tail_end_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨part, h⟩
    have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
    simp only [ite_true] at h
    rw [Label.tailEnd_step hp, byte, ← h]
    cases part
    · simp
    simp only [ite_true]
    step as ⟨next, hn⟩
    rw [← show next.val = pos.val + 1 by scalar_tac]
    exact tail_end_loop_spec src next
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [Label.tailEnd, List.drop_eq_nil_of_le hp]
termination_by (specSource src).length - pos.val
decreasing_by scalar_tac

@[step]
theorem tail_end_spec (src : Slice U8) (pos : Usize) :
    tail_end src pos ⦃ r => r.val = Label.tailEnd (specSource src) pos.val ⦄ :=
  tail_end_loop_spec src pos

@[step]
theorem label_end_spec (src : Slice U8) (pos : Usize) :
    label_end src pos ⦃ r => r.map (·.val) = Label.read ((specSource src).drop pos.val) pos.val ⦄ := by
  unfold label_end
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [List.drop_eq_nil_of_le hp, Label.read]
  have hp : pos.val < (specSource src).length := by scalar_tac
  step as ⟨b, hb⟩
  step as ⟨start, h⟩
  have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
  simp only [Bool.false_eq_true, ite_false] at h
  rw [List.drop_eq_getElem_cons hp, Label.read, byte, ← h]
  cases start
  · simp
  simp only [ite_true]
  step as ⟨next, hn⟩
  step as ⟨stop, hs⟩
  simp [hs, Label.tailEnd, hn]

private theorem variable_bytes (s : Spec.PHP.Source) (pos : Nat) :
    Label.readVariable s pos =
      if Spec.PHP.byteIs s 0 36 then Label.read (s.drop 1) (pos + 1) else none := by
  cases s with
  | nil => rfl
  | cons b rest =>
    by_cases h : b = 36 <;> simp [Label.readVariable, Spec.PHP.byteIs, Spec.PHP.readByte, h]

@[step]
theorem variable_end_spec (src : Slice U8) (pos : Usize) :
    variable_end src pos ⦃ r => r.map (·.val) = Label.readVariable ((specSource src).drop pos.val) pos.val ⦄ := by
  unfold variable_end
  step as ⟨dollar, hd⟩
  rw [variable_bytes, ← hd]
  cases dollar
  · simp
  have room := Spec.PHP.byteIs_lt hd.symm
  rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at room
  have hp : pos.val + 1 ≤ src.length := by scalar_tac
  simp only [ite_true]
  step as ⟨next, hn⟩
  rw [List.drop_drop, ← show next.val = pos.val + 1 by scalar_tac]
  exact label_end_spec src next

theorem label_end_longest (src : Slice U8) (pos : Usize) :
    label_end src pos ⦃ r => ∀ j, r.map (·.val) = some j ↔
      Label.Span ((specSource src).drop pos.val) pos.val j ∧
      ∀ k, Label.Span ((specSource src).drop pos.val) pos.val k → k ≤ j ⦄ := by
  apply WP.spec_mono (label_end_spec src pos)
  intro r hr j
  rw [hr]
  exact Label.read_iff

theorem variable_end_progress (src : Slice U8) (pos : Usize) :
    variable_end src pos ⦃ r => ∀ j, r = some j → pos.val + 2 ≤ j.val ∧ j.val ≤ src.length ⦄ := by
  apply WP.spec_mono (variable_end_spec src pos)
  rintro _ h j rfl
  have bounds := Label.variable_progress (stop := j.val) h.symm
  simp only [List.length_drop, specSource, List.length_map] at bounds
  scalar_tac

end seedbed_php.label
