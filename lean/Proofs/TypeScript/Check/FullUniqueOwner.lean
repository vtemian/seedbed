import Proofs.TypeScript.Check.FullUniqueModifiers
import Proofs.TypeScript.Check.FullTupleMember
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_operator_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

def Owner.view : Owner → Full.TypeOperator.Owner
  | .Variable => .localVar
  | .Property => .property
  | .Field => .field
  | .Other => .other

private theorem owner_spec (t : Tag) : owner t ⦃ r => r.view = Full.TypeOperator.owner t.view ⦄ := by
  cases t <;> simp only [owner, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem list_eq (t : Tag) : declaration_list t = ok (t.view == .variableDeclarationList) := by
  cases t <;> rfl

private theorem statement_eq (t : Tag) : statement t = ok (t.view == .variableStatement) := by
  cases t <;> rfl

private theorem constant_eq (f : check_view.Flags) :
    constant f.declaration = ok (f.view.declarationKind == some .const) := by
  simp only [check_view.Flags.view]
  cases f.declaration with
  | none => rfl
  | some d => cases d <;> rfl

private theorem list_spec (all : Complete src x) (path : (projection src x).Path s fs) (i : Usize) :
    list x s i ⦃ r => r = Full.TypeOperator.group ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [list]
  apply WP.spec_bind (signatures.parent_spec path i)
  intro got found
  cases cut : (Full.CheckCursor.path fs).drop i.val with
  | nil =>
    rw [cut] at found
    cases found
    exact (WP.spec_ok _).mpr rfl
  | cons a xs =>
    rw [cut] at found
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [list_eq, hdr.tag, Std.bind_ok]
      cases on : a.parent.kind == .variableDeclarationList with
      | false =>
        cases xs <;> simp only [Full.TypeOperator.group, on, Bool.false_and] <;>
          exact (WP.spec_ok _).mpr rfl
      | true =>
        simp only [↓reduceIte]
        have room := type_path.room path cut
        step as ⟨j, hj⟩
        have next := signatures.parent_spec path j
        rw [type_path.after cut hj] at next
        apply WP.spec_bind next
        intro second valid
        cases xs with
        | nil =>
          cases valid
          exact (WP.spec_ok _).mpr rfl
        | cons b rest =>
          cases valid with
          | some outer =>
            apply WP.spec_bind (all.header outer)
            rintro _ ⟨group, rfl, other⟩
            simp only [statement_eq, other.tag, Std.bind_ok, constant_eq, hdr.flags,
              Full.TypeOperator.group, on, Bool.true_and]
            cases b.parent.kind == .variableStatement <;> exact (WP.spec_ok _).mpr rfl

private theorem declarator_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (node : At src x h n) (i : Usize) (span : text.Span) :
    declarator x s h i span ⦃ r => Found r (Full.TypeOperator.declarator
      (specSpan span) n ((Full.CheckCursor.path fs).drop i.val)) ⦄ := by
  rw [declarator, Full.TypeOperator.declarator]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = answer at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info key hdr =>
    simp only [signatures.identifier_tag_eq, hdr.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, bne]
    by_cases on : (key.kind == .identifier) = true
    · simp only [on, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (list_spec all path i)
      intro result eq
      rw [← eq]
      cases result with
      | none => exact method_check.report_spec (marks.emit_variable_spec span _ rfl)
      | some b =>
        cases b
        · exact method_check.report_spec (marks.emit_constant_spec info.span _ hdr.span)
        · exact (WP.spec_ok _).mpr .none
    · simp only [on, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact method_check.report_spec (marks.emit_binding_spec span _ rfl)

private theorem outside_loop_spec (all : Complete src x)
    (path : (projection src x).Path s fs) (span : text.Span) (i : Usize) :
    outside_loop x s span i ⦃ r => Found r (Full.TypeOperator.outside (specSpan span)
      ((Full.CheckCursor.path fs).drop i.val)) ⦄ := by
  rw [outside_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Full.TypeOperator.outside_cons]
    have atParent := signatures.parent_spec path i
    rw [List.drop_eq_getElem_cons inside] at atParent
    apply WP.spec_bind atParent
    intro got found
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      step as ⟨j, hj⟩
      rw [← hj]
      simp only [tuple.grouped_eq, hdr.tag, Std.bind_ok]
      cases (Full.CheckCursor.path fs)[i.val].parent.kind == .parenthesizedType with
      | true => exact outside_loop_spec all path span j
      | false =>
        apply WP.spec_bind (owner_spec info.tag)
        intro action eq
        rw [hdr.tag] at eq
        simp only [Full.TypeOperator.check, ← eq, Bool.false_eq_true, ↓reduceIte]
        cases action with
        | Variable => exact declarator_spec all path present j span
        | Field => exact property_spec all present true
        | Property => exact property_spec all present false
        | Other => exact method_check.report_spec (marks.emit_placement_spec span _ rfl)
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr .none
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem outside_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (span : text.Span) :
    outside x s span ⦃ r => Found r
      (Full.TypeOperator.outside (specSpan span) (Full.CheckCursor.path fs)) ⦄ := by
  simpa only [outside, show (0#usize).val = 0 from rfl, List.drop_zero] using
    outside_loop_spec all path span 0#usize

end seedbed_typescript.check.type_operator_check
