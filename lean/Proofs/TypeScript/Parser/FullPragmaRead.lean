import Proofs.TypeScript.Parser.FullPragmaItem
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma

open Spec.TypeScript

def PragmaIssue.view : PragmaIssue → Full.PragmaIssue
  | .InvalidReference r => .invalidReference (specSpan r)
  | .InvalidMode r => .invalidMode (specSpan r)
  | .DuplicateModule r => .duplicateModule (specSpan r)

def Directive.view : Directive → Full.Directive
  | .Reference issue => .reference (issue.map PragmaIssue.view)
  | .ModuleName range value => .moduleName (specSpan range) value

private theorem reference_issue_spec (range : text.Span) (value : entry.Reference) :
    reference_issue range value ⦃ issue => issue.map PragmaIssue.view =
      (Full.Pragma.reference (specSpan range) value.view).referenceIssue ⦄ := by
  cases value with
  | Types _ mode _ => cases mode <;> rw [reference_issue, WP.spec_ok] <;> rfl
  | NoDefaultLib | Invalid | Lib | Path => rw [reference_issue, WP.spec_ok]; rfl

private theorem project_spec (item : Option entry.Pragma) :
    project item ⦃ r => r.map Directive.view = (item.map entry.Pragma.view).bind Full.directive ⦄ := by
  rw [project.eq_def]
  cases item with
  | none => rw [WP.spec_ok]; rfl
  | some value =>
    cases value with
    | Reference range refValue =>
      step with reference_issue_spec range refValue as ⟨issue, hi⟩
      simp [Directive.view, entry.Pragma.view, Full.directive, hi]
    | Amd range amd =>
      cases amd with
      | Module key =>
        simp [Directive.view, entry.Pragma.view, entry.Amd.view, Full.directive, specSpan]
      | Dependency => rw [WP.spec_ok]; rfl

theorem read_spec (src : Slice U8) (item : token.Trivia)
    (lo : item.span.start.val ≤ item.span.stop.val)
    (hi : item.span.stop.val ≤ (specSource src).length) :
    read src item ⦃ r => r.map Directive.view =
      Full.readDirective (specSource src) (specTrivia item) ⦄ := by
  rw [read, Full.readDirective]
  step with entry.one_spec src item lo hi as ⟨value, eq⟩
  rw [← eq]
  exact project_spec value

end seedbed_typescript.parser.full.pragma
