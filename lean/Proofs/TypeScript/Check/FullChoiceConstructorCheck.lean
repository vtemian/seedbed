import Proofs.TypeScript.Check.FullObserve
import Proofs.TypeScript.Parser.FullCheckComplete
import Spec.TypeScript.Full.CheckChoiceConstructorCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.constructor_check.plan

open Spec.TypeScript parser.full parser.full.check_stack parser.full.check_view
open Full.ChoicePlan

private theorem owner_eq (tag : Tag) : owner tag = ok (tag.view == .«constructor») := by
  cases tag <;> rfl

theorem check_constructor_check_using
    {src : Source} {file : source_file.SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src file) (incoming : At src file h n)
    {info : Header} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (path : List Full.Ancestor) :
    check_constructor_check file h info ⦃ r => Reports Full.ChoiceConstructorCheck.group r
      (Full.ChoiceConstructorCheck.group.classifier env ⟨n, path⟩) ⦄ := by
  change check_constructor_check file h info ⦃ r => Reports Full.ChoiceConstructorCheck.group r
    (Full.constructorIssue env ⟨n, path⟩) ⦄
  rw [← ctor_exact, check_constructor_check]
  simp only [owner_eq, hdr.tag, Std.bind_ok, Plan.run, ctorPlan, beq_iff_eq]
  by_cases on : n.kind = .«constructor»
  case neg =>
    simp only [on, ↓reduceIte]
    exact (WP.spec_ok _).mpr .none
  simp only [on, ↓reduceIte]
  apply observe.arm_spec (priority := 102#usize)
    (g := Full.ChoiceConstructorCheck.group) (n := n) (read := observe.inner_range file h 1#usize)
  · decide
  · exact observe.inner_range_spec (slot := 1#usize) (role := "typeParameters") all incoming
      (by rw [on]; decide)
  apply observe.arm_spec (priority := 103#usize)
    (g := Full.ChoiceConstructorCheck.group) (n := n) (read := observe.child_span file h 3#usize)
  · decide
  · exact observe.child_span_spec (slot := 3#usize) (role := "type") all incoming
      (by rw [on]; rfl)
  exact (WP.spec_ok _).mpr .none

theorem check_constructor_check_spec : ∀ {src : Source} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : file.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    (env : Full.CheckEnv) (path : List Full.Ancestor),
    check.constructor_check.plan.check_constructor_check file h info ⦃ r => check_stack.AllHits r
      (Full.ChoiceConstructorCheck.group.entries.filterMap (Full.SyntaxCheck.issue env ⟨n, path⟩)) ⦄ := by
  intro src file kind f valid h n incoming info hdr env path
  apply WP.spec_mono (check_constructor_check_using (complete_file valid) incoming hdr env path)
  exact fun _ report => Reports.exact_hits Full.ChoiceConstructorCheck.registered report

theorem fold_spec
    {src : Source} {file : source_file.SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src file) (incoming : At src file h n)
    {info : Header} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (path : List Full.Ancestor) :
    Implements env ⟨n, path⟩ Full.ChoiceConstructorCheck.group.entries (fun best => do
      let hit ← check_constructor_check file h info
      check_stack.earlier best hit) := by
  intro best answer prior
  exact Reports.implements Full.ChoiceConstructorCheck.registered (check_constructor_check_using all incoming hdr env path) prior

end seedbed_typescript.check.constructor_check.plan
