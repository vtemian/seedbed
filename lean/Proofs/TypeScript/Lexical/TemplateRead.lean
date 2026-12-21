import Proofs.TypeScript.Lexical.TemplateRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

abbrev Summary := Span × Bool × Spec.TypeScript.TemplateDelimiter × Spec.TypeScript.TemplateFlags

def specLiteral (t : TemplateLiteral) : Summary :=
  (specSpan t.span, t.continuation, specDelimiter t.delimiter, specFlags t.flags)

def summary (t : Spec.TypeScript.TemplateLiteral) : Summary :=
  (t.span, t.continuation, t.delimiter, t.flags)

private def finish (start : Nat) (continuation tagged : Bool) :
    Except Diagnostic (Spec.TypeScript.TemplateDelimiter × Nat × Spec.TypeScript.TemplateFlags) →
      Except Diagnostic (Option Summary)
  | .error d => .error d
  | .ok (delimiter, stop, flags) =>
    match if tagged then none else flags.issue with
    | some d => .error d
    | none => .ok (some (⟨start, stop⟩, continuation, delimiter, flags))

private theorem template_summary (src : Source) (start : Nat) (continuation tagged : Bool) :
    (templateLiteral src start continuation tagged).map (Option.map summary) =
      match templateStart src start continuation with
      | none => .ok none
      | some pos => finish start continuation tagged
          ((templateRun src pos (!continuation || tagged)).map (foldRun .plain)) := by
  unfold templateLiteral
  cases templateStart src start continuation with
  | none => rfl
  | some pos =>
    simp only
    cases templateRun src pos (!continuation || tagged) with
    | error => rfl
    | ok run =>
      obtain ⟨us, delimiter, stop⟩ := run
      let t : Spec.TypeScript.TemplateLiteral := ⟨⟨start, stop⟩, continuation, delimiter, us⟩
      have hf : us.foldl Spec.TypeScript.TemplateFlags.add .plain = t.flags := t.fold_flags
      simp only [Except.map, foldRun, hf, finish]
      have hi : t.flags.issue = us.findSome? Spec.TypeScript.TemplateUnit.issue := rfl
      rw [hi]
      cases (if tagged then none else us.findSome? Spec.TypeScript.TemplateUnit.issue) <;> rfl

theorem read_template_spec (src : Slice U8) (pos : Usize) (continuation tagged : Bool) :
    scan_template_literal src pos continuation tagged ⦃ r => specLex (Option.map specLiteral) r =
      (templateLiteral (specSource src) pos.val continuation tagged).map (Option.map summary) ⦄ := by
  unfold scan_template_literal
  rw [template_summary]
  have ho : (if continuation then ok 125#u8 else ok 96#u8) =
      ok (if continuation then 125#u8 else 96#u8) := by cases continuation <;> rfl
  rw [ho, Std.bind_ok]
  step as ⟨head, hh⟩
  have hs : head.map (·.val) = templateStart (specSource src) pos.val continuation := by
    cases continuation <;> exact hh
  rw [← hs]
  cases head with
  | none => simp [specLex]
  | some start =>
    have hp : (if continuation then ok tagged else ok true) =
        ok (!continuation || tagged) := by cases continuation <;> rfl
    simp only [hp, Std.bind_ok, Option.map_some]
    step as ⟨run, hr⟩
    rw [← hr]
    cases run with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, finish]
    | Ok triple =>
      obtain ⟨delimiter, stop, flags⟩ := triple
      cases tagged <;> cases hi : flags.issue <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch, specLex, specRun,
          finish, specFlags, hi, specLiteral, specSpan]

end seedbed_typescript.scanner.template
