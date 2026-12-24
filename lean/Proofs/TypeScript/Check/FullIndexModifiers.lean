import Proofs.TypeScript.Parser.FullRoleSearch
import Proofs.TypeScript.Parser.FullCheckEdges
import Spec.TypeScript.Full.CheckIndexRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.index

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}

def Policy.view : Policy → Full.IndexCheck.Policy
  | .Owner cls => .owner cls
  | .Parameter => .parameter

theorem signature_eq (k : Tag) : signature k = ok (k.view == .indexSignature) := by
  cases k <;> rfl

theorem decorator_eq (k : Tag) : decorator k = ok (k.view == .decorator) := by
  cases k <;> rfl

private theorem class_like_eq (k : Tag) : class_like k = ok k.view.classLike := by
  cases k <;> rfl

private def ownerClause (ro st cls : Bool) : Result Bool := do
  let b ← ok ro
  let b1 ← if b then ok true else if cls then ok st else ok false
  ok (¬ b1)

private theorem rejected_owner (k : Tag) (cls : Bool) :
    rejected k (.Owner cls) = ownerClause (k.view == .readonlyKeyword)
      (k.view == .staticKeyword) cls := by
  cases k <;> rfl

private theorem rejected_kind (k : Tag) (p : Policy) : rejected k p = ok (match p with
    | .Owner cls => k.view != .readonlyKeyword && !(cls && k.view == .staticKeyword)
    | .Parameter => k.view != .decorator) := by
  cases p with
  | Owner cls =>
    rw [rejected_owner]
    change _ = ok (!(k.view == .readonlyKeyword) && !(cls && k.view == .staticKeyword))
    cases k.view == .readonlyKeyword <;> cases k.view == .staticKeyword <;> cases cls <;> simp [ownerClause]
  | Parameter =>
    rw [rejected, decorator_eq, Std.bind_ok]
    change _ = ok (!(k.view == .decorator))
    cases k.view == .decorator <;> simp

private theorem rejected_eq {info : Header} (read : HeaderRel info n) (p : Policy) :
    rejected info.tag p = ok (p.view.reject n) := by
  rw [rejected_kind, read.tag]
  cases p <;> rfl

theorem in_class_spec (all : Complete src file)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection src file).Path s fs) :
    in_class file s ⦃ r => r = (Full.CheckCursor.path fs).head?.any (·.parent.kind.classLike) ⦄ := by
  rw [in_class]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro f rel
  have zero {α : Type} (xs : List α) : xs[(0#usize).val]? = xs.head? := by cases xs <;> rfl
  rw [zero] at rel
  generalize (Full.CheckCursor.path fs).head? = parent at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present _ =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, owner⟩
    simp only [class_like_eq, owner.tag]
    exact (WP.spec_ok _).mpr rfl

private theorem scan_modifiers_steps (all : Complete src file) (incoming : At src file h n)
    {slot : Usize} (pos : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "modifiers")
    (policy : Policy) (i : Usize) :
    scan_modifiers_loop i file h slot policy ⦃ r =>
      roles.Viewed r (((n.childrenAt "modifiers").drop i.val).find? policy.view.reject) ⦄ := by
  rw [scan_modifiers_loop]
  apply WP.spec_bind (roles.child_room_spec all incoming pos i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt "modifiers")[i.val]? = a at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)]
    exact (WP.spec_ok _).mpr .none
  | @some k m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    rw [List.drop_eq_getElem_cons inside, eq, List.find?_cons]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, data⟩
    simp only [rejected_eq data, Std.bind_ok]
    cases policy.view.reject m
    · have safe := room k rfl
      simp only [Bool.false_eq_true, ite_false]
      step as ⟨j, hj⟩
      rw [← hj]
      exact scan_modifiers_steps all incoming pos policy j
    · exact (WP.spec_ok _).mpr (.some data)
termination_by (n.childrenAt "modifiers").length - i.val
decreasing_by scalar_decr_tac

theorem bad_spec (all : Complete src file) (incoming : At src file h n) (policy : Policy) :
    bad file h policy ⦃ r => roles.Viewed r (Full.IndexCheck.bad n policy.view) ⦄ := by
  rw [bad, Full.IndexCheck.bad]
  apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers") all incoming rfl)
  intro r rel
  cases rel with
  | none off =>
    rw [(Full.CheckView.absence n "modifiers" off).1]
    exact (WP.spec_ok _).mpr .none
  | some pos => exact scan_modifiers_steps all incoming pos policy 0#usize

end seedbed_typescript.check.index
