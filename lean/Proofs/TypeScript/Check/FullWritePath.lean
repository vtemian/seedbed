import Proofs.TypeScript.Check.FullWriteReads
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.write.path

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Route.view : Route → Full.WriteCheck.Route
  | .Binary => .binary
  | .Unary => .unary
  | .Loop => .loop
  | .Skip => .skip
  | .Spread => .spread
  | .Shorthand => .shorthand
  | .Property => .property
  | .Stop => .stop

def Step.view : Step → Full.WriteCheck.Step
  | .Answer result => .answer result
  | .Next check => .next check

private theorem route_spec (t : Tag) :
    route t ⦃ r => r.view = Full.WriteCheck.route t.view ⦄ := by
  cases t <;> simp only [route, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem object_eq (t : Tag) :
    object t = ok (t.view == .objectLiteralExpression) := by
  cases t <;> rfl

variable {src : Source} {file : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem action_spec (all : Complete src file)
    {f : Frame} {n : Full.Node} {label : String} {t : Tag} (parent : At src file f.parent n)
    (key : RoleRel f.role label) (ht : t.view = n.kind) :
    action file f t ⦃ r => r.view = Full.WriteCheck.action ⟨n, label⟩ ⦄ := by
  rw [action, Full.WriteCheck.action]
  apply WP.spec_bind (route_spec t)
  intro k eq
  rw [ht] at eq
  rw [← eq]
  cases k with
  | Binary =>
    simp only [site.role_eq key 72#usize "left" rfl, Std.bind_ok]
    cases label == "left" with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (symbol_spec all parent .Any)
      rintro _ rfl
      exact (WP.spec_ok _).mpr rfl
  | Unary =>
    apply WP.spec_bind (writes_spec all parent ht)
    rintro _ rfl
    exact (WP.spec_ok _).mpr rfl
  | Loop =>
    simp only [site.role_eq key 7#usize "initializer" rfl, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl
  | Shorthand | Property =>
    simp only [site.role_eq key 4#usize "name" rfl, Std.bind_ok]
    cases label == "name" <;> exact (WP.spec_ok _).mpr rfl
  | Skip | Spread | Stop => exact (WP.spec_ok _).mpr rfl

private theorem assigned_loop_spec (all : Complete src file)
    (path : (projection src file).Path s fs) (i : Usize) (need : Bool) :
    assigned_loop file s i need ⦃ r => r =
      Full.WriteCheck.remaining need ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [assigned_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside]
    have atParent := path.ancestor i
    rw [List.getElem?_eq_getElem inside] at atParent
    apply WP.spec_bind atParent
    intro frame valid
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor at valid ⊢
    obtain ⟨parent, label⟩ := ancestor
    cases valid with
    | some seen hr =>
      apply WP.spec_bind (all.header seen)
      rintro _ ⟨info, rfl, hdr⟩
      cases need with
      | true =>
        simp only [Full.WriteCheck.required, object_eq, hdr.tag, Std.bind_ok, ↓reduceIte]
        cases parent.kind == .objectLiteralExpression with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          simp only [↓reduceIte]
          step as ⟨j, hj⟩
          rw [← hj]
          exact assigned_loop_spec all path j false
      | false =>
        rw [Full.WriteCheck.advance]
        apply WP.spec_bind (action_spec all seen hr hdr.tag)
        intro result eq
        rw [← eq]
        cases result with
        | Answer => exact (WP.spec_ok _).mpr rfl
        | Next required =>
          step as ⟨j, hj⟩
          rw [← hj]
          exact assigned_loop_spec all path j required
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    cases need <;> exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by all_goals scalar_decr_tac

theorem assigned_from (all : Complete src file) (path : (projection src file).Path s fs)
    (i : Usize) :
    assigned file s i ⦃ r => r = Full.assignmentPath ((Full.CheckCursor.path fs).drop i.val) ⦄ :=
  assigned_loop_spec all path i false

theorem assigned_spec (all : Complete src file) (path : (projection src file).Path s fs) :
    assigned file s 0#usize ⦃ r => r = Full.assignmentPath (Full.CheckCursor.path fs) ⦄ := by
  have seen := assigned_from all path 0#usize
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at seen
  exact seen

end seedbed_typescript.check.write.path
