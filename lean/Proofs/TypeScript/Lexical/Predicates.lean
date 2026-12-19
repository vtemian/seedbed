import Proofs.TypeScript.Lexical.Line
import Spec.TypeScript.Lexical.Trivia
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.trivia

open Spec.TypeScript

@[step]
theorem match_pair_spec (src : Slice U8) (pos : Usize) (a b : U8) :
    match_pair src pos a b ⦃ r => r.map (·.val) = matchBytes (specSource src) pos.val [a.val, b.val] ⦄ := by
  unfold match_pair
  step as ⟨x, hx⟩
  rw [matchBytes, ← hx]
  cases x with
  | none => simp
  | some first =>
    simp [specByteStep, bne_iff_ne, u8_eq_iff]
    split
    · step as ⟨y, hy⟩
      rw [matchBytes, ← hy]
      cases y <;> simp [specByteStep, matchBytes]
      split <;> simp
    · simp

def runP : Run → Continue
  | .Space => fun b _ => Initial.space b
  | .LineText => beforeLine
  | .BeforeBreak => fun b bs => beforeClose b bs && beforeLine b bs
  | .BeforeClose => beforeClose

theorem keep_spec (src : Slice U8) (pos : Usize) (s : source.ByteStep) (run : Run)
    (h : readByte (specSource src) pos.val = some (specByteStep s)) :
    keep src pos s.value run ⦃ r => r = runP run s.value.val ((specSource src).drop s.next.val) ⦄ := by
  have hd := byte_suffix h
  dsimp only [specByteStep] at hd
  have hl : beforeLine s.value.val ((specSource src).drop s.next.val) =
      (lineTerminatorSequence (specSource src) pos.val).isNone := by
    apply Bool.eq_iff_iff.mpr
    simp [beforeLine, ← hd, line_drop_none]
  have hc : beforeClose s.value.val ((specSource src).drop s.next.val) =
      (matchBytes (specSource src) pos.val [42, 47]).isNone := by
    apply Bool.eq_iff_iff.mpr
    simp [beforeClose, ← hd, matchBytes_drop_none]
  unfold keep
  cases run <;> simp only [runP, hl, hc]
  · split <;> simp_all [Initial.space, u8_eq_iff] <;> try decide
    exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  · step as ⟨x, hx⟩
    simp [← hx]
  · step as ⟨x, hx⟩
    simp [← hx]
    split
    next hnone =>
      step as ⟨y, hy⟩
      simp [← hy, hnone]
    · simp_all
  · step as ⟨x, hx⟩
    simp [← hx]

end seedbed_typescript.scanner.trivia
