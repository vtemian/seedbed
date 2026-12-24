import Proofs.TypeScript.Parser.FullCheckEdges
import Spec.TypeScript.Full.CheckOperatorRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operator

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem grouping_eq (tag : Tag) :
    grouping tag = ok (tag.view == .parenthesizedExpression) := by
  cases tag <;> rfl

private theorem outside_loop_spec (all : Complete src x)
    (path : (projection src x).Path s fs) (i : Usize) :
    outside_loop x s i ⦃ r =>
      r.map Tag.view = Full.OperatorCheck.outside ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [outside_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Full.OperatorCheck.outside_cons]
    have atParent := path.ancestor i
    rw [List.getElem?_eq_getElem inside] at atParent
    apply WP.spec_bind atParent
    intro frame valid
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor at valid ⊢
    obtain ⟨parent, role⟩ := ancestor
    cases valid with
    | some present _ =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [grouping_eq, hdr.tag, Std.bind_ok]
      cases parent.kind == .parenthesizedExpression with
      | false => exact (WP.spec_ok _).mpr (congrArg some hdr.tag)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        step as ⟨j, hj⟩
        rw [← hj]
        exact outside_loop_spec all path j
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem outside_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    outside x s ⦃ r => r.map Tag.view =
      Full.OperatorCheck.outside (Full.CheckCursor.path fs) ⦄ := by
  simpa only [outside, List.drop_zero] using outside_loop_spec all path 0#usize

theorem deleted_eq (parent : Option Tag) :
    deleted parent = ok ((parent.map Tag.view).any (· == .deleteExpression)) := by
  cases parent with
  | none => rfl
  | some tag => cases tag <;> rfl

end seedbed_typescript.check.operator
