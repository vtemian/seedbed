import Proofs.TypeScript.Check.FullOperatorSides
import Proofs.TypeScript.Parser.FullCheckEdges
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operator.nullish

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

open Full.OperatorCheck

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem parent_spec (all : Complete src x) (incoming : At src x h n)
    (path : (projection src x).Path s fs) (on : n.kind = .binaryExpression) :
    parent x h s ⦃ r => r.map specSpan = compareParent ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [parent, compareParent]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got edge
  change (projection src x).Parent got (Full.CheckCursor.path fs)[0]? at edge
  rw [← List.head?_eq_getElem?] at edge
  generalize (Full.CheckCursor.path fs).head? = p at edge ⊢
  cases edge with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present _ =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, rel⟩
    simp only [binary_eq, rel.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some, beq_iff_eq]
    split
    next yes => exact outer_spec all present yes
    next => exact ungrouped_spec all incoming on

theorem check_spec (all : Complete src x) (incoming : At src x h n)
    (path : (projection src x).Path s fs) (env : Full.CheckEnv) :
    check x h s ⦃ r => r.map specSpan =
      coalescing.run env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check, coalescing_run]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, rel⟩
  simp only [binary_eq, rel.tag, Std.bind_ok, beq_iff_eq]
  split
  next yes =>
    rw [binary_on yes]
    apply WP.spec_bind (symbol_spec all incoming yes .Question)
    intro found correct
    rw [correct, Token.onNode]
    split
    · exact parent_spec all incoming path yes
    · exact (WP.spec_ok _).mpr rfl
  next no =>
    rw [binary_off no]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.operator.nullish
