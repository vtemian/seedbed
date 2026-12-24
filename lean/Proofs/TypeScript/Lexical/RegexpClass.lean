import Proofs.TypeScript.Lexical.RegexpText
import Spec.TypeScript.Lexical.RegexpClass
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.regexp

open Spec.TypeScript

@[step]
theorem class_step_spec (src : Slice U8) (origin pos : Usize) :
    class_step src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r = regexpClassStep (specSource src) origin.val pos.val ⦄ := by
  unfold class_step regexpClassStep
  step as ⟨close, hc⟩
  rw [← hc]
  cases close <;> simp [specLex]
  exact text_spec src origin pos

private theorem scan_regexp_class_loop_spec (src : Slice U8) (origin pos : Usize) :
    scan_regexp_class_loop src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r = (regexpRun (specSource src)
        (regexpClassStep (specSource src) origin.val)
        (regexpClassStep_progress (specSource src) origin.val) pos.val).map
          (fun close => some (close + 1)) ⦄ := by
  rw [scan_regexp_class_loop, regexpRun.eq_def _ _ (regexpClassStep_progress _ _)]
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Except.map]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases opt with
    | none =>
      obtain ⟨last, hc⟩ := Option.isSome_iff_exists.mp (regexpClassStep_none.mp he.symm)
      obtain ⟨hw, hu⟩ := matchBytes_bounds hc
      have hb : pos.val + 1 ≤ (specSource src).length := by simpa [hw] using hu (by decide)
      have hm : (specSource src).length ≤ Usize.max := by simp [specSource]
      step as ⟨stop, hs⟩
      simp [specLex, Except.map, hs]
    | some next =>
      have hv := regexpClassStep_progress (specSource src) origin.val he.symm
      exact scan_regexp_class_loop_spec src origin next
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hv.1 hv.2) hv.1

@[step]
theorem scan_regexp_class_spec (src : Slice U8) (origin pos : Usize) :
    scan_regexp_class src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r = regexpClass (specSource src) origin.val pos.val ⦄ := by
  unfold scan_regexp_class regexpClass
  step as ⟨first, hf⟩
  rw [← hf]
  cases first with
  | none => simp [specLex]
  | some start => exact scan_regexp_class_loop_spec src origin start

end seedbed_typescript.scanner.regexp
