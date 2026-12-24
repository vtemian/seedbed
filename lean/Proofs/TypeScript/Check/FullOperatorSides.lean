import Proofs.TypeScript.Check.FullOperatorSymbol
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operator.nullish

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

open Full.OperatorCheck hiding symbol outer right ungrouped

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

theorem outer_spec (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .binaryExpression) :
    outer x h ⦃ r => r.map specSpan = Full.OperatorCheck.outer n ⦄ := by
  rw [outer, outer_eq on]
  apply WP.spec_bind (symbol_spec all incoming on .Or)
  intro found correct
  rw [correct, Token.onNode]
  split
  next =>
    apply WP.spec_bind (at_spec (k := 0#usize) (role := "left") all incoming (by rw [on]; rfl))
    intro got edge
    generalize n.atRole "left" = left at edge ⊢
    cases edge with
    | none => exact (WP.spec_ok _).mpr rfl
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, rel⟩
      simp only [binary_eq, rel.tag, Std.bind_ok, Option.bind_some]
      split
      · exact (WP.spec_ok _).mpr (congrArg some rel.span)
      · exact (WP.spec_ok _).mpr rfl
  next => exact (WP.spec_ok _).mpr rfl

private theorem right_spec (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .binaryExpression) :
    right x h ⦃ r => r.map specSpan = Full.OperatorCheck.right n ⦄ := by
  rw [right, right_eq]
  apply WP.spec_bind (at_spec (k := 2#usize) (role := "right") all incoming (by rw [on]; rfl))
  intro got edge
  generalize n.atRole "right" = r at edge ⊢
  cases edge with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some _ child present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, rel⟩
    simp only [binary_eq, rel.tag, Std.bind_ok, Option.bind_some, beq_iff_eq]
    split
    next yes =>
      rw [binary_on yes]
      apply WP.spec_bind (symbol_spec all present yes .And)
      intro found correct
      rw [correct, Token.onNode]
      split
      · exact (WP.spec_ok _).mpr (congrArg some rel.span)
      · exact (WP.spec_ok _).mpr rfl
    next no =>
      rw [binary_off no]
      exact (WP.spec_ok _).mpr rfl

theorem ungrouped_spec (all : Complete src x) (incoming : At src x h n)
    (on : n.kind = .binaryExpression) :
    ungrouped x h ⦃ r => r.map specSpan = Full.OperatorCheck.ungrouped n ⦄ := by
  rw [ungrouped, ungrouped_eq]
  apply WP.spec_bind (at_spec (k := 0#usize) (role := "left") all incoming (by rw [on]; rfl))
  intro got edge
  generalize n.atRole "left" = l at edge ⊢
  cases edge with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, rel⟩
    simp only [binary_eq, rel.tag, Std.bind_ok, Option.bind_some, beq_iff_eq]
    split
    next yes =>
      apply WP.spec_bind (symbol_spec all present yes .Logical)
      intro found correct
      rw [correct, Token.onNode]
      split
      · exact (WP.spec_ok _).mpr (congrArg some rel.span)
      · exact (WP.spec_ok _).mpr rfl
    next => exact right_spec all incoming on

end seedbed_typescript.check.operator.nullish
