import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckOperatorRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operator

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

open Full.OperatorCheck hiding tagged

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem tagged_eq (tag : Tag) :
    tagged tag = ok (tag.view == .taggedTemplateExpression) := by
  cases tag <;> rfl

private theorem template_spec (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .taggedTemplateExpression) :
    template x h ⦃ r => r.map specSpan = (n.atRole "template").map (·.span) ⦄ := by
  rw [template]
  apply WP.spec_bind (at_spec (k := 3#usize) (role := "template") all incoming (by rw [on]; rfl))
  intro item view
  generalize n.atRole "template" = value at view ⊢
  cases view with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, rel⟩
    exact (WP.spec_ok _).mpr (congrArg some rel.span)

theorem optional_tag_spec (all : Complete src x) (incoming : At src x h n)
    (env : Full.CheckEnv) (path : List Full.Ancestor) :
    optional_tag x h ⦃ r => r.map specSpan = optionalTag.run env ⟨n, path⟩ ⦄ := by
  rw [optional_tag, optionalTag_run]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, rel⟩
  have flag : info.flags.optional_chain = n.flags.optionalChain :=
    congrArg Full.Flags.optionalChain rel.flags
  simp only [tagged_eq, rel.tag, Std.bind_ok, beq_iff_eq]
  split
  next yes =>
    rw [Full.OperatorCheck.tagged, flag]
    cases n.flags.optionalChain with
    | true => exact template_spec all incoming yes
    | false =>
      apply WP.spec_bind (at_spec (k := 1#usize) (role := "questionDotToken")
        all incoming (by rw [yes]; rfl))
      intro got view
      generalize n.atRole "questionDotToken" = item at view ⊢
      cases view with
      | none => exact (WP.spec_ok _).mpr rfl
      | some present => exact template_spec all incoming yes
  next => exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.operator
