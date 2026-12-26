import Proofs.TypeScript.Check.FullMethodObject
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.method_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem method_tag_eq (tag : Tag) : method_tag tag = ok (tag.view == .methodDeclaration) := by
  cases tag <;> rfl

theorem object_tag_eq (tag : Tag) :
    object_tag tag = ok (tag.view == .objectLiteralExpression) := by
  cases tag <;> rfl

private theorem class_member_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (on : n.kind = .methodDeclaration) :
    class_member src x h ⦃ r => Found r (Full.Methods.classMember (specSource src) n) ⦄ := by
  rw [class_member, Full.Methods.classMember]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
  intro opt rel
  generalize n.atRole "name" = key at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info key hdr =>
    apply WP.spec_bind (has_spec (key := 23#usize) (role := "asteriskToken") all incoming rfl)
    rintro _ rfl
    simp only [identifier_eq src hdr .Constructor "constructor" rfl, Std.bind_ok,
      Option.bind_eq_bind, Option.bind_some]
    have endCheck :
        (do
          let declared ← accessor_check.abstract_member x h
          if declared then
            let body ← has x h 21#usize
            if body then
              let issue ← marks.emit_abstract_body info.span
              ok (some issue)
            else ok none
          else ok none)
          ⦃ r => Found r (do
            guard (n.hasModifier .abstractKeyword && n.hasRole "body")
            return (⟨"abstract_body", by decide⟩, key.span)) ⦄ := by
      apply WP.spec_bind (accessor_check.abstract_at_spec all incoming (modifiers_position on))
      rintro _ rfl
      cases n.hasModifier .abstractKeyword with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        apply WP.spec_bind (has_spec (key := 21#usize) (role := "body") all incoming rfl)
        rintro _ rfl
        cases n.hasRole "body" with
        | false => exact (WP.spec_ok _).mpr .none
        | true => exact report_spec (marks.emit_abstract_body_spec info.span _ hdr.span)
    cases n.hasRole "asteriskToken" <;> cases key.identifierIs (specSource src) "constructor" <;>
      first | exact endCheck | exact report_spec (marks.emit_generator_name_spec info.span _ hdr.span)

theorem check_method_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_method_check src x h info s ⦃ r => Found r
      (Full.ChoiceMethodCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.methodIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_method_check, Full.Methods.method_eq, bytes]
  simp only [method_tag_eq, hdr.tag, Std.bind_ok, beq_iff_eq, Full.Methods.owner]
  by_cases on : n.kind = .methodDeclaration
  · simp only [ite_eq_left on]
    apply WP.spec_bind (owner_spec path)
    intro p rel
    generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = owner at rel ⊢
    cases rel with
    | none => exact (WP.spec_ok _).mpr .none
    | @some key v present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨owner, rfl, ownerHdr⟩
      simp only [object_tag_eq, accessor_check.class_like_eq, ownerHdr.tag, Std.bind_ok,
        Option.bind_some, Full.Methods.memberOf]
      cases v.kind == .objectLiteralExpression with
      | true => exact object_member_spec all incoming on info.span.stop (congrArg Span.stop hdr.span)
      | false =>
        cases v.kind.classLike with
        | true => exact class_member_spec all incoming on
        | false => exact (WP.spec_ok _).mpr .none
  · simp only [ite_eq_right on]
    exact (WP.spec_ok _).mpr .none

theorem check_method_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_method_check src x h info s ⦃ r => Found r
      (Full.ChoiceMethodCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_method_check_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.method_check
