import Proofs.TypeScript.Check.FullChoiceMethodCheckBody
import Proofs.TypeScript.Check.FullBindingOwner
import Proofs.TypeScript.Check.FullChoiceParameterPropertyMarks
import Proofs.TypeScript.Parser.FullCheckListLoop
import Spec.TypeScript.Full.CheckPropertySteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.parameter_property

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

private abbrev Found := Reports Full.ChoiceParameterProperty.group

private theorem property_modifier_eq (t : Tag) :
    property_modifier t = ok (Full.PropertyCheck.declares t.view) := by
  cases t <;> rfl

private theorem parameter_eq (t : Tag) : parameter t = ok (t.view == .parameter) := by
  cases t <;> rfl

private theorem constructor_eq (t : Tag) : constructor t = ok (t.view == .«constructor») := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private def scanLoop (x : SourceFile) (h : Handle) : ListLoop Unit Bool where
  run i _ := declares_loop i x h
  done _ _ := ok false
  body i _ k := do
    let found ← header x k
    match found with
    | none =>
      let j ← i + 1#usize
      declares_loop j x h
    | some info =>
      let hit ← property_modifier info.tag
      if hit then ok true
      else
        let j ← i + 1#usize
        declares_loop j x h

private theorem unroll (x : SourceFile) (h : Handle) : (scanLoop x h).Unroll x h 0#usize := by
  intro i st
  simp only [scanLoop]
  rw [declares_loop]
  rfl

private theorem declares_spec (all : Complete src x) (node : At src x h n)
    (on : n.kind = .parameter) :
    declares x h ⦃ r => r = (n.childrenAt "modifiers").any fun m =>
      Full.PropertyCheck.declares m.kind ⦄ := by
  rw [declares]
  have pos : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers" := by
    rw [on]
    rfl
  let goal := (n.childrenAt "modifiers").any fun m => Full.PropertyCheck.declares m.kind
  refine ListLoop.correct (scanLoop x h) all node pos (unroll x h)
    (fun _ _ ps => ps.any (fun m => Full.PropertyCheck.declares m.kind) = goal)
    (fun r => r = goal) ?_ ?_ 0#usize () rfl
  · intro i st eq
    exact (WP.spec_ok _).mpr eq
  · intro i st k v vs eq present room again
    simp only [scanLoop]
    rw [List.any_cons] at eq
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [property_modifier_eq, hdr.tag, Std.bind_ok]
    cases hit : Full.PropertyCheck.declares v.kind with
    | true =>
      rw [hit] at eq
      exact (WP.spec_ok _).mpr eq
    | false =>
      rw [hit] at eq
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨j, move⟩
      exact again j () move eq

private theorem classify_spec {bytes : Slice U8} (all : Complete (specSource bytes) x)
    (node : At (specSource bytes) x h n) {info : Header} (hdr : HeaderRel info n) (built : Bool) :
    classify bytes x h info built ⦃ r => Found r
      (Full.PropertyCheck.classify (specSource bytes) n built) ⦄ := by
  rw [classify, Full.PropertyCheck.classify]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got rel
  generalize n.atRole "name" = value at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key word good =>
    simp only [parameter_check.pattern_eq, good.tag, Std.bind_ok, Option.bind_some]
    cases word.kind.bindingPattern with
    | true => exact method_check.report_spec (marks.emit_pattern_spec _ _ hdr.span)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (has_spec (key := 3#usize) (role := "dotDotDotToken") all node rfl)
      rintro _ rfl
      cases n.hasRole "dotDotDotToken" with
      | true => exact method_check.report_spec (marks.emit_rest_spec _ _ hdr.span)
      | false =>
        cases built with
        | false => exact method_check.report_spec (marks.emit_owner_spec _ _ hdr.span)
        | true =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true,
            identifier_eq bytes good .Constructor "constructor" rfl, Std.bind_ok]
          cases word.identifierIs (specSource bytes) "constructor" with
          | false => exact (WP.spec_ok _).mpr .none
          | true => exact method_check.report_spec (marks.emit_name_spec _ _ good.span)

theorem check_parameter_property_ready {bytes : Slice U8}
    (all : Complete (specSource bytes) x) (node : At (specSource bytes) x h n)
    {info : Header} (hdr : HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource bytes) x).Path s fs)
    (env : Full.CheckEnv) (text : env.src = specSource bytes) :
    check_parameter_property bytes x h info s ⦃ r => Found r
      (Full.ChoiceParameterProperty.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.propertyIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_parameter_property, Full.PropertyCheck.issue_eq, Full.PropertyCheck.issue, text]
  simp only [parameter_eq, hdr.tag, Std.bind_ok]
  by_cases on : n.kind = .parameter
  · rw [beq_iff_eq.mpr on]
    simp only [↓reduceIte, Bool.true_and]
    apply WP.spec_bind (declares_spec all node on)
    rintro _ rfl
    cases (n.childrenAt "modifiers").any fun m => Full.PropertyCheck.declares m.kind with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (owner_spec path)
      intro owner found
      generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | @some key outer present =>
        apply WP.spec_bind (all.header present)
        rintro _ ⟨above, rfl, seen⟩
        simp only [signature_eq, constructor_eq, seen.tag, Std.bind_ok, Option.bind_some]
        cases outer.kind.signature with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          simp only [↓reduceIte]
          cases outer.kind == .«constructor» with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Bool.false_and]
            exact classify_spec all node hdr false
          | true =>
            apply WP.spec_bind (has_spec (key := 21#usize) (role := "body") all present rfl)
            rintro _ rfl
            exact classify_spec all node hdr (outer.hasRole "body")
  · rw [beq_eq_false_iff_ne.mpr on]
    exact (WP.spec_ok _).mpr .none

theorem check_parameter_property_using {src : Slice U8} {file : SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs) :
    check_parameter_property src file h info s ⦃ r => Found r
      (Full.ChoiceParameterProperty.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_parameter_property_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.parameter_property
