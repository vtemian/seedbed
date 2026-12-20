import Proofs.TypeScript.Lexical.Line
import Proofs.TypeScript.Lexical.Radix
import Proofs.TypeScript.View
import Spec.TypeScript.Lexical.Run
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.digits

open Spec.TypeScript

private theorem read_empty {src : Source} {pos : Nat} (h : readByte src pos = none) :
    src.drop pos = [] := by
  apply List.drop_eq_nil_of_le
  simpa [readByte] using h

private theorem read_step {src : Source} {pos : Nat} {s : source.ByteStep}
    (h : readByte src pos = some (specByteStep s)) :
    src.drop pos = s.value.val :: src.drop s.next.val ∧ s.next.val = pos + 1 := by
  refine ⟨byte_suffix h, ?_⟩
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
  exact (congrArg ByteStep.next he).symm

theorem scan_digits_loop_spec (pos : Usize) (src : Slice U8) (radix : Radix) (sep : Bool) :
    scan_digits_loop pos src radix sep ⦃ r =>
      specLex (Option.map specRun) r =
        (digitTail (specRadix radix) pos.val sep ((specSource src).drop pos.val)).map some ⦄ := by
  unfold scan_digits_loop
  step as ⟨x, hx⟩
  cases x with
  | none => simp [read_empty hx.symm, digitTail, specLex, specRun, Except.map]
  | some s =>
    have hs : readByte (specSource src) pos.val = some (specByteStep s) := hx.symm
    obtain ⟨hb, hn⟩ := read_step hs
    rw [hb, digitTail.eq_def]
    simp only [u8_eq_iff, UScalar.ofNatCore_val_eq]
    split
    · step as ⟨x, hx⟩
      cases x with
      | none => simp [read_empty hx.symm, specLex, specLexError, Except.map]
      | some d =>
        have hd : readByte (specSource src) s.next.val = some (specByteStep d) := hx.symm
        obtain ⟨hb', hn'⟩ := read_step hd
        rw [hb']
        dsimp only
        split
        · simp [specLex, specLexError, Except.map, hn]
        · step as ⟨ok, hok⟩
          rw [← hok]
          split
          · have he : d.next.val = pos.val + 2 := by rw [hn', hn]
            rw [← he]
            exact scan_digits_loop_spec d.next src radix true
          · simp [specLex, specLexError, Except.map]
    · step as ⟨ok, hok⟩
      rw [← hok]
      split
      · rw [← hn]
        exact scan_digits_loop_spec s.next src radix sep
      · simp [specLex, specRun, Except.map]
termination_by ((specSource src).drop pos.val).length
decreasing_by
  · rw [hb, hb']
    simp
  · rw [hb]
    simp

@[step]
theorem scan_digits_spec (src : Slice U8) (pos : Usize) (radix : Radix) :
    scan_digits src pos radix ⦃ r =>
      specLex (Option.map specRun) r =
        Spec.TypeScript.digits (specSource src) pos.val (specRadix radix) ⦄ := by
  unfold scan_digits Spec.TypeScript.digits
  step as ⟨x, hx⟩
  cases x with
  | none => simp [read_empty hx.symm, specLex]
  | some s =>
    have hs : readByte (specSource src) pos.val = some (specByteStep s) := hx.symm
    obtain ⟨hb, hn⟩ := read_step hs
    rw [hb]
    simp only [u8_eq_iff, UScalar.ofNatCore_val_eq]
    split
    · simp [specLex, specLexError]
    · step as ⟨ok, hok⟩
      rw [← hok]
      split
      · rw [← hn]
        exact scan_digits_loop_spec s.next src radix false
      · simp [specLex]

end seedbed_typescript.scanner.digits
