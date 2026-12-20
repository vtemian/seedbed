import Proofs.TypeScript.Lexical.RegexpClass
import Spec.TypeScript.Lexical.RegexpBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.regexp

open Spec.TypeScript

@[step]
theorem body_step_spec (src : Slice U8) (origin pos : Usize) :
    body_step src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r = regexpBodyStep (specSource src) origin.val pos.val ⦄ := by
  unfold body_step regexpBodyStep
  step as ⟨close, hc⟩
  rw [← hc]
  cases close <;> simp [specLex]
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ((_ | next) | err) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  exact text_spec src origin pos

private theorem scan_regexp_body_loop_spec (src : Slice U8) (origin pos : Usize) :
    scan_regexp_body_loop src origin pos ⦃ r =>
      specLex (·.val) r = regexpBody (specSource src) origin.val pos.val ⦄ := by
  rw [scan_regexp_body_loop, regexpBody, regexpRun.eq_def _ _ (regexpBodyStep_progress _ _)]
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ((_ | next) | err) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  exact scan_regexp_body_loop_spec src origin next
termination_by (specSource src).length - pos.val
decreasing_by
  obtain ⟨hl, hh⟩ := regexpBodyStep_progress (specSource src) origin.val he.symm
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem scan_regexp_body_spec (src : Slice U8) (origin pos : Usize) :
    scan_regexp_body src origin pos ⦃ r =>
      specLex (·.val) r = regexpBody (specSource src) origin.val pos.val ⦄ :=
  scan_regexp_body_loop_spec src origin pos

end seedbed_typescript.scanner.regexp
