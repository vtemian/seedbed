import Proofs.TypeScript.Lexical.Line
import Spec.TypeScript.Lexical.Scan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.run

open Spec.TypeScript

@[step]
theorem digit_spec (byte : U8) : digit byte ⦃ r => r = Initial.digit byte.val ⦄ := by
  unfold digit
  repeat' split
  all_goals simp [Initial.digit]
  all_goals scalar_tac

@[step]
theorem name_start_spec (byte : U8) : name_start byte ⦃ r => r = Initial.nameStart byte.val ⦄ := by
  unfold name_start
  repeat' split
  all_goals simp_all [Initial.nameStart, u8_eq_iff]
  all_goals first | decide | exact ⟨by assumption, by assumption⟩

@[step]
theorem name_part_spec (byte : U8) : name_part byte ⦃ r => r = Initial.namePart byte.val ⦄ := by
  unfold name_part Initial.namePart
  step as ⟨b, hb⟩
  rw [← hb]
  cases b
  · simpa using digit_spec byte
  · simp

theorem matchBytes_append (src : Source) (pos : Nat) (xs ys : Source) :
    matchBytes src pos (xs ++ ys) =
      (matchBytes src pos xs).bind fun mid => matchBytes src mid ys := by
  induction xs generalizing pos with
  | nil => simp [matchBytes]
  | cons x xs ih =>
    cases h : readByte src pos with
    | none => simp [matchBytes, h]
    | some s => by_cases hx : s.value = x <;> simp [matchBytes, h, hx, ih]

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
  | .LineText => beforeLine
  | .BeforeBreak => fun b bs => beforeClose b bs && beforeLine b bs
  | .BeforeClose => beforeClose
  | .Digits => fun b _ => Initial.digit b
  | .Name jsx => fun b _ => Initial.namePart b || (jsx && b == 45)
  | .RegexBody => fun b bs => b != 47 && b != 92 && b != 91 && beforeLine b bs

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
  · exact digit_spec s.value
  · step as ⟨b, hb⟩
    rw [← hb]
    split_ifs <;> simp_all [u8_eq_iff]
    exact Bool.eq_iff_iff.mpr (by simp)
  · split <;> simp_all [u8_eq_iff]
    · exact fun h => (h rfl).elim
    · exact fun _ h => (h rfl).elim
    · exact fun _ _ h => (h rfl).elim
    step as ⟨x, hx⟩
    simp [← hx]
    exact fun _ => ⟨by assumption, by assumption, by assumption⟩

theorem scan_run_loop_spec (pos : Usize) (src : Slice U8) (run : Run) :
    scan_run_loop pos src run ⦃ r =>
      r.val = runEnd (runP run) (specSource src) pos.val ⦄ := by
  unfold scan_run_loop
  step as ⟨x, hx⟩
  cases x with
  | none =>
    rw [runEnd_eof hx.symm]
    simp
  | some s =>
    have hs : readByte (specSource src) pos.val = some (specByteStep s) := hx.symm
    obtain ⟨hl, hh⟩ := readByte_progress hs
    step with keep_spec src pos s run hs as ⟨b, hb⟩
    rw [runEnd_step hs]
    simp only [specByteStep, ← hb]
    split
    · exact scan_run_loop_spec s.next src run
    · simp
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem scan_run_spec (src : Slice U8) (pos : Usize) (run : Run) :
    scan_run src pos run ⦃ r =>
      r.val = runEnd (runP run) (specSource src) pos.val ⦄ :=
  scan_run_loop_spec pos src run

end seedbed_typescript.scanner.run
