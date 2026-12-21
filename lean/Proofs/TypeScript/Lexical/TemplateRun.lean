import Proofs.TypeScript.Lexical.TemplateStep
import Proofs.TypeScript.Lexical.StringFlags
import Spec.TypeScript.Lexical.TemplateFlags
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

def specFlags (flags : TemplateFlags) : Spec.TypeScript.TemplateFlags :=
  ⟨string.specFlags flags.escapes, flags.issue.map specLexError⟩

def specRun (run : TemplateDelimiter × Usize × TemplateFlags) :=
  (specDelimiter run.1, run.2.1.val, specFlags run.2.2)

def foldRun (acc : Spec.TypeScript.TemplateFlags)
    (run : List Spec.TypeScript.TemplateUnit × Spec.TypeScript.TemplateDelimiter × Nat) :=
  (run.2.1, run.2.2, run.1.foldl Spec.TypeScript.TemplateFlags.add acc)

@[step]
theorem advance_spec (flags : TemplateFlags) (unit : TemplateUnit) :
    advance flags unit ⦃ r => r.1.val = (specUnit unit).next ∧
      specFlags r.2 = (specFlags flags).add (specUnit unit) ⦄ := by
  unfold advance
  cases unit with
  | Decoded u =>
    step as ⟨escapes, he⟩
    simp [specFlags, specUnit, Spec.TypeScript.TemplateFlags.add, he,
      Spec.TypeScript.TemplateUnit.next, string_escape.specUnit]
  | Invalid span issue =>
    obtain ⟨escapes, first⟩ := flags
    cases first <;> simp [core.option.Option.is_some, specFlags, specUnit,
      Spec.TypeScript.TemplateFlags.add, Spec.TypeScript.TemplateUnit.next, specSpan]

private theorem template_run_loop_spec (src : Slice U8) (pos : Usize) (permissive : Bool)
    (flags : TemplateFlags) :
    template_run_loop src pos permissive flags ⦃ r => specLex specRun r =
      (templateRun (specSource src) pos.val permissive).map (foldRun (specFlags flags)) ⦄ := by
  rw [template_run_loop, templateRun]
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with (⟨delim, last⟩ | unit) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specStep, Except.map, specRun, foldRun]
  have hv := templateStep_valid he.symm
  step as ⟨next, acc, hn, ha⟩
  refine WP.spec_mono (template_run_loop_spec src next permissive acc) ?_
  intro r hr
  refine hr.trans ?_
  rw [hn, ha]
  cases templateRun (specSource src) (specUnit unit).next permissive <;> rfl
termination_by (specSource src).length - pos.val
decreasing_by
  rw [hn]
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hv.1 hv.2.1) hv.1

@[step]
theorem template_run_spec (src : Slice U8) (pos : Usize) (permissive : Bool) :
    template_run src pos permissive ⦃ r => specLex specRun r =
      (templateRun (specSource src) pos.val permissive).map (foldRun .plain) ⦄ :=
  template_run_loop_spec src pos permissive ⟨⟨false, false, false⟩, none⟩

end seedbed_typescript.scanner.template
