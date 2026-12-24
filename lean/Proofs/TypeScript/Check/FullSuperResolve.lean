import Proofs.TypeScript.Check.FullSuperOwner
import Proofs.TypeScript.Check.FullContainerOffset
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.super_check

open Spec.TypeScript
open parser.full check_stack check_view source_file

variable {src : Source} {file : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem object_eq (t : Tag) : owner.object t = ok (t.view == .objectLiteralExpression) := by
  cases t <;> rfl

namespace owner

theorem resolve_spec (all : Complete src file)
    (path : (projection src file).Path s fs) (i : Usize) (q : Query) {member : Full.Node}
    (seen : At src file q.member member) (kind : q.tag.view = member.kind) :
    resolve file s i q ⦃ r => r.map Fault.view =
      Full.superMember q.call q.computed member ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [resolve]
  apply WP.spec_bind (illegal_spec q.call q.computed)
  intro fault bad
  have ancestor := path.ancestor i
  rw [← List.head?_drop] at ancestor
  apply WP.spec_bind ancestor
  intro frame pair
  generalize (Full.CheckCursor.path fs).drop i.val = suffix at pair ⊢
  cases suffix with
  | nil =>
    cases pair
    exact (WP.spec_ok _).mpr (congrArg some bad)
  | cons a rest =>
    obtain ⟨parent, key⟩ := a
    cases pair with
    | some present _ =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      rw [Full.SuperCheck.member_cons, Full.SuperCheck.ownerIssue]
      apply WP.spec_bind (admissible_spec all q seen kind)
      rintro _ rfl
      simp only [object_eq, accessor_check.class_like_eq, hdr.tag, Std.bind_ok]
      cases Full.SuperCheck.admissible q.call member with
      | false => exact (WP.spec_ok _).mpr (congrArg some bad)
      | true =>
        cases parent.kind == .objectLiteralExpression with
        | true => exact (WP.spec_ok _).mpr rfl
        | false =>
          cases cls : parent.kind.classLike with
          | false => exact (WP.spec_ok _).mpr (congrArg some bad)
          | true =>
            apply WP.spec_bind (inherits_spec all present cls)
            rintro _ rfl
            cases Full.SuperCheck.inherits (parent.childrenAt "heritageClauses") <;>
              exact (WP.spec_ok _).mpr rfl

end owner

private theorem decorator_owner_eq (t : Tag) :
    decorator_owner t = ok (Full.decoratorOwner t.view) := by
  cases t <;> rfl

private theorem parameter_eq (t : Tag) : parameter t = ok (t.view == .parameter) := by
  cases t <;> rfl

theorem after_decorator_spec (all : Complete src file)
    (path : (projection src file).Path s fs) (i : Usize) :
    after_decorator file s i ⦃ r => r.val =
      Full.decoratorSkip ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [after_decorator]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    apply WP.spec_bind (container.owner_spec all path i)
    intro parent a
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside] at a ⊢
    cases parent with
    | none => cases a
    | some p =>
      have ep : p.view = (Full.CheckCursor.path fs)[i.val].parent.kind := Option.some.inj a
      step as ⟨j, hj⟩
      apply WP.spec_bind (container.owner_spec all path j)
      intro outer b
      rw [hj] at b
      generalize (Full.CheckCursor.path fs).drop (i.val + 1) = rest at b ⊢
      cases rest with
      | nil =>
        cases outer with
        | none => exact (WP.spec_ok _).mpr rfl
        | some => cases b
      | cons a rest =>
        cases outer with
        | none => cases b
        | some m =>
          have em : m.view = a.parent.kind := Option.some.inj b
          simp only [Full.decoratorSkip, parameter_eq, decorator_owner_eq, ep, em, Std.bind_ok]
          cases (Full.CheckCursor.path fs)[i.val].parent.kind == .parameter <;>
            cases Full.decoratorOwner a.parent.kind <;>
              cases Full.decoratorOwner (Full.CheckCursor.path fs)[i.val].parent.kind <;>
                exact (WP.spec_ok _).mpr rfl
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.super_check
