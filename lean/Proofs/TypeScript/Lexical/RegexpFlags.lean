import Proofs.TypeScript.Lexical.IdentifierClass
import Proofs.TypeScript.Lexical.ReadCharacter
import Spec.TypeScript.Lexical.RegexpFlags
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.regexp

open Spec.TypeScript

@[step]
theorem flag_step_spec (src : Slice U8) (pos : Usize) :
    flag_step src pos ⦃ r =>
      specLex (Option.map (·.val)) r = regexpFlagStep (specSource src) pos.val ⦄ := by
  unfold flag_step regexpFlagStep
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ((_ | s) | e) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, utf8.specCharacter]
  step as ⟨b, hb⟩
  rw [← hb]
  cases b <;> simp

private theorem scan_regexp_flags_loop_spec (src : Slice U8) (pos : Usize) :
    scan_regexp_flags_loop src pos ⦃ r =>
      specLex (·.val) r = regexpFlags (specSource src) pos.val ⦄ := by
  rw [scan_regexp_flags_loop, regexpFlags, regexpRun.eq_def (specSource src)
    (regexpFlagStep (specSource src)) (regexpFlagStep_progress (specSource src))]
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ((_ | next) | e) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  exact scan_regexp_flags_loop_spec src next
termination_by (specSource src).length - pos.val
decreasing_by
  obtain ⟨hl, hh⟩ := regexpFlagStep_progress (specSource src) he.symm
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem scan_regexp_flags_spec (src : Slice U8) (pos : Usize) :
    scan_regexp_flags src pos ⦃ r =>
      specLex (·.val) r = regexpFlags (specSource src) pos.val ⦄ :=
  scan_regexp_flags_loop_spec src pos

end seedbed_typescript.scanner.regexp
