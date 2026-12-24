import Proofs.TypeScript.Parser.FullCheckComplete
import Proofs.TypeScript.Parser.FullCheckChoice
import Proofs.TypeScript.Parser.FullCheckListLoop
import Proofs.TypeScript.Parser.FullSignalWord
import Spec.TypeScript.Full.CheckAccessorSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.signatures

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open Full.Signatures
open parser.full.file_module (Word spells_eq)

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem parameters_spec (t : Tag) :
    parameters t ⦃ r => r.map (·.val) = parameterSlot t.view ⦄ := by
  cases t <;> simp only [parameters, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

theorem signature_eq (t : Tag) : signature t = ok t.view.signature := by
  obtain ⟨r, hr, hp⟩ := parser.file.result_of_spec (parameters_spec t)
  rw [signature, hr, Std.bind_ok, ← slot_present, ← hp]
  cases r <;> rfl

theorem has_spec {key : Usize} {role : String} (all : Complete src x) (incoming : At src x h n)
    (known : Full.CheckView.roleKey key.val = some role) :
    has x h key ⦃ r => r = n.hasRole role ⦄ := by
  rw [has]
  apply WP.spec_bind (roles.first_spec all incoming known)
  intro r rel
  unfold Full.Node.hasRole
  generalize n.atRole role = answer at rel ⊢
  cases rel <;> exact (WP.spec_ok _).mpr rfl

theorem parent_spec (path : (projection src x).Path s fs) (i : Usize) :
    parent s i ⦃ r => ChildView src x r
      (((Full.CheckCursor.path fs).drop i.val).head?.map Full.Ancestor.parent) ⦄ := by
  rw [parent, List.head?_drop]
  apply WP.spec_bind (path.ancestor i)
  intro r rel
  generalize (Full.CheckCursor.path fs)[i.val]? = answer at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | some present _ => exact (WP.spec_ok _).mpr (.some present)

theorem owner_spec (path : (projection src x).Path s fs) :
    parent s 0#usize ⦃ r => ChildView src x r
      ((Full.CheckCursor.path fs).head?.map Full.Ancestor.parent) ⦄ :=
  parent_spec path 0#usize

theorem name_code {r : Role} {key : String} (hr : RoleRel r key) :
    r = 4#usize ↔ key = "name" := by
  constructor
  · intro eq
    subst r
    exact Option.some.inj (hr.symm.trans (show Full.CheckView.roleKey (4#usize).val = some "name" from rfl))
  · intro eq
    subst key
    have pos := Full.CheckView.role_injective hr
      (show Full.CheckView.roleKey (4#usize).val = some "name" from rfl)
    change (r : Usize) = 4#usize
    scalar_tac

private theorem identifier_tag_eq (t : Tag) :
    identifier_tag t = ok (t.view == .identifier) := by
  cases t <;> rfl

theorem identifier_eq (bytes : Slice U8) {info : Header} (hdr : HeaderRel info n)
    (w : parser.full.file_module.Word) (text : String) (word : w.text = Initial.ascii text) :
    identifier bytes info w = ok (n.identifierIs (specSource bytes) text) := by
  rw [identifier, identifier_tag_eq, hdr.tag, Full.Node.identifierIs]
  cases n.kind == .identifier
  · simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  · simp only [Std.bind_ok, Bool.true_and, ↓reduceIte, spells_eq, word, ← hdr.span, specSpan]

theorem starts_receiver_spec {bytes : Slice U8} (all : Complete (specSource bytes) x)
    (incoming : At (specSource bytes) x h n) :
    starts_receiver bytes x h ⦃ r => r = isThis (specSource bytes) n ⦄ := by
  rw [starts_receiver, isThis]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
  intro r rel
  generalize n.atRole "name" = answer at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr rfl
  | some hdr =>
    simp only [identifier_eq bytes hdr .This "this" rfl]
    exact (WP.spec_ok _).mpr rfl

theorem ambient_eq {info : Header} (hdr : HeaderRel info n) :
    info.flags.ambient = n.flags.ambient := congrArg Full.Flags.ambient hdr.flags

end seedbed_typescript.check.signatures
