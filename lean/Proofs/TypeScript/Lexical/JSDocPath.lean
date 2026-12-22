import Proofs.TypeScript.Lexical.IdentifierUnit
import Proofs.TypeScript.Lexical.SpaceClass
import Spec.TypeScript.Lexical.JSDocPath
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.jsdoc

open Spec.TypeScript

def specPathName : PathName → Spec.TypeScript.PathName
  | .Outside => .outside
  | .Literal => .literal
  | .Escaped => .escaped

def specPathStep (p : Usize × PathName) := (p.1.val, specPathName p.2)

@[step]
theorem unit_spec (state : PathName) (src : Slice U8) (pos : Usize) :
    unit state src pos ⦃ r => specLex (Option.map identifier.specUnit) r =
      (specPathName state).unit (specSource src) pos.val ⦄ := by
  cases state with
  | Outside => exact identifier.scan_identifier_start_spec src pos
  | Literal | Escaped => exact identifier.scan_identifier_part_spec src pos

@[step]
theorem extend_spec (state : PathName) (item : identifier.IdentifierUnit) :
    extend state item ⦃ r => specPathName r =
      (specPathName state).extend (identifier.specUnit item) ⦄ := by
  unfold extend
  obtain ⟨_, _, escape⟩ := item
  cases state <;> cases escape <;>
    simp [core.option.Option.is_some, specPathName, identifier.specUnit, Spec.TypeScript.PathName.extend]

@[step]
theorem path_stop_spec (value : U32) :
    path_stop value ⦃ r => r = jsdocPathStop value.val ⦄ := by
  unfold path_stop
  split <;> try (simp only [WP.spec_ok]; decide +kernel)
  simp_all [space.u32_eq_iff, jsdocPathStop] <;> grind

@[step]
theorem path_step_spec (src : Slice U8) (pos : Usize) (state : PathName) :
    path_step src pos state ⦃ r => specLex (Option.map specPathStep) r =
      jsdocPathStep (specSource src) pos.val (specPathName state) ⦄ := by
  unfold path_step jsdocPathStep
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with (_ | item) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  · step as ⟨ch, hc⟩
    rw [← hc]
    rcases ch with (_ | s) | err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, utf8.specCharacter]
    step as ⟨stop, hs⟩
    rw [← hs]
    cases stop
    · by_cases hy : s.value.val = 45 <;> cases state <;>
        simp [specLex, specPathStep, specPathName, space.u32_eq_iff, hy]
    · simp [specLex]
  · step as ⟨next, hn⟩
    simp [specLex, specPathStep, hn, identifier.specUnit]

private theorem path_run_loop_spec (src : Slice U8) (pos : Usize) (state : PathName) :
    path_run_loop src pos state ⦃ r => specLex (fun q => q.val) r =
      jsdocPathRun (specSource src) pos.val (specPathName state) ⦄ := by
  rw [path_run_loop, jsdocPathRun]
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with (_ | ⟨next, after⟩) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specPathStep]
  have hv := jsdocPathStep_valid he.symm
  exact path_run_loop_spec src next after
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hv.1 hv.2) hv.1

@[step]
theorem path_run_spec (src : Slice U8) (pos : Usize) (state : PathName) :
    path_run src pos state ⦃ r => specLex (fun q => q.val) r =
      jsdocPathRun (specSource src) pos.val (specPathName state) ⦄ :=
  path_run_loop_spec src pos state

end seedbed_typescript.scanner.jsdoc
