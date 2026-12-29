import SeedbedRust.Funs
import Spec.Rust.Input
open Aeneas Aeneas.Std Result

namespace seedbed_rust

def specSource (src : Slice U8) : Spec.Rust.Source :=
  src.val.map (·.val)

def specByteStep (b : input.ByteStep) : Spec.Rust.ByteStep :=
  ⟨b.value.val, b.next.val⟩

@[step]
theorem input.read_byte_spec (src : Slice U8) (pos : Usize) :
    input.read_byte src pos ⦃ r =>
      r.map specByteStep = Spec.Rust.readByte (specSource src) pos.val ⦄ := by
  unfold input.read_byte Spec.Rust.readByte specSource
  dsimp only
  split
  next =>
    step as ⟨b, hb⟩
    step as ⟨p, hp⟩
    have hnext : p.val = pos.val + 1 := by scalar_tac
    rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]
    simp [specByteStep, hb, hnext]
  next =>
    simp only [WP.spec_ok]
    rw [List.getElem?_eq_none (by simp; scalar_tac)]
    rfl

open Spec.Rust in
theorem normalizedByte_reads (src : Source) (pos : Nat) :
    normalizedByte src pos = (do
      let a ← readByte src pos
      if a.value = 13 then
        match readByte src a.next with
        | some b => if b.value = 10 then some b else some a
        | none => some a
      else some a) := by
  cases h : src[pos]? with
  | none => simp [normalizedByte, readByte, h]
  | some x =>
    by_cases hx : x = 13
    · cases h' : src[pos + 1]? with
      | none => simp [normalizedByte, readByte, h, h', hx]
      | some y =>
        by_cases hy : y = 10 <;> simp [normalizedByte, readByte, h, h', hx, hy]
    · simp [normalizedByte, readByte, h, hx]

@[step]
theorem input.normalized_byte_spec (src : Slice U8) (pos : Usize) :
    input.normalized_byte src pos ⦃ r =>
      r.map specByteStep = Spec.Rust.normalizedByte (specSource src) pos.val ⦄ := by
  unfold input.normalized_byte
  simp only [normalizedByte_reads]
  step as ⟨x, hx⟩
  rw [← hx]
  cases x with
  | none => simp
  | some a =>
    have eq : ∀ b c : U8, b = c ↔ b.val = c.val :=
      fun _ _ => ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp [specByteStep, eq]
    split
    · step as ⟨y, hy⟩
      rw [← hy]
      cases y <;> simp [specByteStep]
      split <;> simp [specByteStep]
    · simp [specByteStep]

end seedbed_rust
