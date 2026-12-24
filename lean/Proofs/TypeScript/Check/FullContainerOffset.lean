import Proofs.TypeScript.Check.FullJumpKey
import Spec.TypeScript.Full.CheckContainerPath
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.container

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem scoped_eq (t : Tag) : «scoped» t = ok (Full.ContainerPath.containerKind t.view) := by
  cases t <;> rfl

theorem selected_eq (t : Tag) (arrows : Bool) :
    selected t arrows = ok (Full.ContainerPath.selected arrows t.view) := by
  rw [selected, scoped_eq, Std.bind_ok, Full.ContainerPath.selected]
  cases Full.ContainerPath.containerKind t.view <;> cases arrows <;>
    first | rfl | cases t <;> rfl

theorem owner_spec (all : Complete src x) (path : (projection src x).Path s fs) (i : Usize) :
    owner x s i ⦃ r => r.map Tag.view =
      ((Full.CheckCursor.path fs).drop i.val).head?.map (·.parent.kind) ⦄ := by
  rw [owner, List.head?_drop]
  apply WP.spec_bind (path.ancestor i)
  intro got hv
  generalize (Full.CheckCursor.path fs)[i.val]? = ancestor at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present _ =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    exact (WP.spec_ok _).mpr (congrArg some hdr.tag)

private theorem parameter_eq (tag : Tag) : parameter tag = ok (tag.view == .parameter) := by
  cases tag <;> rfl

private theorem decorator_skip_spec (p m : Tag) :
    decorator_skip p m ⦃ r => r.val = Full.ContainerPath.decoratorSkip p.view m.view ⦄ := by
  simp only [decorator_skip, parameter_eq, jump.callable_eq, scoped_eq, Std.bind_ok,
    Full.ContainerPath.decoratorSkip]
  cases p.view == .parameter <;> cases m.view.callable <;>
    cases Full.ContainerPath.containerKind p.view <;> exact (WP.spec_ok _).mpr rfl

private theorem after_decorator_spec (all : Complete src x)
    (path : (projection src x).Path s fs) (i : Usize) :
    after_decorator x s i ⦃ r => r.val =
      Full.ContainerPath.offset .decorator ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [after_decorator]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    apply WP.spec_bind (owner_spec all path i)
    intro parent a
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside] at a ⊢
    cases parent with
    | none => cases a
    | some p =>
      have ep : p.view = (Full.CheckCursor.path fs)[i.val].parent.kind := Option.some.inj a
      step as ⟨j, hj⟩
      apply WP.spec_bind (owner_spec all path j)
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
          rw [Full.ContainerPath.offset, ← ep, ← em]
          exact decorator_skip_spec p m
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl

theorem offset_spec (all : Complete src x)
    (path : (projection src x).Path s fs) (i : Usize) (tag : Tag) :
    offset x s i tag ⦃ r => r.val =
      Full.ContainerPath.offset tag.view ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  cases tag <;> first | exact (WP.spec_ok _).mpr rfl | exact after_decorator_spec all path i

end seedbed_typescript.check.container
