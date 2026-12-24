import Proofs.TypeScript.Source
import Spec.TypeScript.Lexical.Line
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

def directLine (src : Source) (pos : Nat) : Option Nat := do
  let a ← readByte src pos
  if a.value = 10 then some a.next
  else if a.value = 13 then
    match readByte src a.next with
    | some b => if b.value = 10 then some b.next else some a.next
    | none => some a.next
  else if a.value = 226 then
    let b ← readByte src a.next
    if b.value = 128 then
      let c ← readByte src b.next
      if c.value = 168 ∨ c.value = 169 then some c.next else none
    else none
  else none

theorem directLine_eq (src : Source) (pos : Nat) :
    directLine src pos = lineTerminatorSequence src pos := by
  unfold directLine lineTerminatorSequence lineTerminators
  cases h : readByte src pos with
  | none => simp [matchBytes, h]
  | some a =>
    by_cases hlf : a.value = 10
    · simp [matchBytes, h, hlf]
    by_cases hcr : a.value = 13
    · cases h2 : readByte src a.next with
      | none => simp [matchBytes, h, h2, hcr]
      | some b =>
        have hab := (readByte_progress h2).1
        by_cases hb : b.value = 10
        · simp [matchBytes, h, h2, hcr, hb, List.max?, Nat.max_eq_right (Nat.le_of_lt hab)]
        · simp [matchBytes, h, h2, hcr, hb]
    by_cases hu : a.value = 226
    · cases h2 : readByte src a.next with
      | none => simp [matchBytes, h, h2, hu]
      | some b =>
        by_cases hb : b.value = 128
        · cases h3 : readByte src b.next with
          | none => simp [matchBytes, h, h2, h3, hu, hb]
          | some c =>
            by_cases hc : c.value = 168
            · simp [matchBytes, h, h2, h3, hu, hb, hc]
            by_cases hd : c.value = 169
            · simp [matchBytes, h, h2, h3, hu, hb, hd]
            · simp [matchBytes, h, h2, h3, hu, hb, hc, hd]
        · simp [matchBytes, h, h2, hu, hb]
    · simp [matchBytes, h, hlf, hcr, hu]

theorem u8_eq_iff (b c : U8) : b = c ↔ b.val = c.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

@[step]
theorem scan_line_terminator_sequence_spec (src : Slice U8) (pos : Usize) :
    scan_line_terminator_sequence src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.lineTerminatorSequence (specSource src) pos.val ⦄ := by
  unfold scan_line_terminator_sequence
  simp only [← directLine_eq, directLine]
  step as ⟨x, hx⟩
  rw [← hx]
  cases x with
  | none => simp
  | some a =>
    simp [specByteStep, u8_eq_iff]
    split
    · simp
    split
    · step as ⟨y, hy⟩
      rw [← hy]
      cases y <;> simp [specByteStep]
      split <;> simp
    split
    · step as ⟨y, hy⟩
      rw [← hy]
      cases y with
      | none => simp
      | some b =>
        simp [specByteStep]
        split
        · step as ⟨z, hz⟩
          rw [← hz]
          cases z <;> simp [specByteStep]
          split_ifs <;> simp_all
        · simp
    · simp

end seedbed_typescript.scanner
