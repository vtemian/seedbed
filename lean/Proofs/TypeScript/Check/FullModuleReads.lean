import Proofs.TypeScript.Parser.FullCheckFind
import Proofs.TypeScript.Check.FullModifiers
import Proofs.TypeScript.Check.FullSignatureReads
import Spec.TypeScript.Full.CheckModuleSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem module_placement.flag_spec (all : Complete src x) (node : At src x h n) (slot : Usize) :
    module_placement.flag x h slot ⦃ r => r = n.slotFlag slot.val ⦄ := by
  rw [module_placement.flag]
  apply WP.spec_bind (flag_of all node slot)
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr rfl
  | some entry =>
    obtain ⟨role, value⟩ := entry
    cases value <;> exact (WP.spec_ok _).mpr rfl

theorem site.word_spec (all : Complete src x) (node : At src x h n) :
    site.token x h ⦃ r => r.map specTokenKind = n.slotToken 0 ⦄ := by
  rw [site.token]
  apply WP.spec_bind (word_of all node 0#usize)
  intro got eq
  change _ = n.slotToken 0 at eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr rfl
  | some entry =>
    obtain ⟨role, value⟩ := entry
    cases value <;> exact (WP.spec_ok _).mpr rfl

namespace external

private theorem alias_eq (t : Tag) : «alias» t = ok (t.view == .importEqualsDeclaration) := by
  cases t <;> rfl

private theorem reference_eq (t : Tag) :
    reference t = ok (t.view == .externalModuleReference) := by
  cases t <;> rfl

private theorem declaration_eq (t : Tag) :
    declaration t = ok (t.view == .importDeclaration || t.view == .exportDeclaration) := by
  cases t <;> rfl

private theorem required_spec (all : Complete src x) (node : At src x h n) :
    required x h ⦃ r => ChildView src x r ((n.atRole "moduleReference").bind fun target =>
      if target.kind == .externalModuleReference then target.atRole "expression" else none) ⦄ := by
  rw [required]
  apply WP.spec_bind (roles.first_spec (key := 54#usize) (role := "moduleReference") all node rfl)
  intro got found
  generalize n.atRole "moduleReference" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key target present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [reference_eq, hdr.tag, Std.bind_ok, Option.bind_some]
    cases target.kind == .externalModuleReference with
    | false => exact (WP.spec_ok _).mpr .none
    | true => exact roles.first_spec (key := 10#usize) (role := "expression") all present rfl

private def reads (n : Full.Node) : Option Full.Node :=
  if n.kind == .importEqualsDeclaration then
    (n.atRole "moduleReference").bind fun target =>
      if target.kind == .externalModuleReference then target.atRole "expression" else none
  else if n.kind == .importDeclaration || n.kind == .exportDeclaration then
    n.atRole "moduleSpecifier"
  else none

private theorem reads_eq (n : Full.Node) : n.externalSpecifier = reads n := by
  rw [Full.Node.externalSpecifier, reads]
  cases n.kind == .importEqualsDeclaration with
  | true =>
    cases n.atRole "moduleReference" with
    | none => rfl
    | some target =>
      by_cases on : target.kind = .externalModuleReference <;> simp [guard, on]
  | false =>
    cases n.kind == .importDeclaration || n.kind == .exportDeclaration <;> rfl

theorem specifier_spec (all : Complete src x) (node : At src x h n) {info : Header}
    (hdr : HeaderRel info n) :
    specifier x h info.tag ⦃ r => ChildView src x r n.externalSpecifier ⦄ := by
  rw [specifier, reads_eq, reads]
  simp only [alias_eq, declaration_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .importEqualsDeclaration with
  | true => exact required_spec all node
  | false =>
    cases n.kind == .importDeclaration || n.kind == .exportDeclaration with
    | true => exact roles.first_spec (key := 51#usize) (role := "moduleSpecifier") all node rfl
    | false => exact (WP.spec_ok _).mpr .none

end external

namespace modifier_check

private theorem module_eq (t : Tag) : module t = ok (t.view == .moduleDeclaration) := by
  cases t <;> rfl

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

theorem ambient_module_spec (all : Complete src x) (node : At src x h n) {info : Header}
    (hdr : HeaderRel info n) :
    ambient_module x h info ⦃ r => r = n.ambientModule ⦄ := by
  have global : info.flags.global = n.flags.globalAugmentation :=
    congrArg Full.Flags.globalAugmentation hdr.flags
  rw [ambient_module, Full.Node.ambientModule]
  simp only [module_eq, hdr.tag, Std.bind_ok, global]
  cases n.kind == .moduleDeclaration with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases n.flags.globalAugmentation with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
      intro got found
      generalize n.atRole "name" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some good =>
        simp only [text_eq, good.tag]
        exact (WP.spec_ok _).mpr rfl

theorem in_namespace_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (i : Usize) :
    in_namespace x s i ⦃ r => r =
      Full.Modifiers.namespaceOwner ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [in_namespace]
  apply WP.spec_bind (signatures.parent_spec path i)
  generalize (Full.CheckCursor.path fs).drop i.val = rest
  intro got found
  cases rest with
  | nil =>
    cases found
    exact (WP.spec_ok _).mpr rfl
  | cons a outer =>
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [module_eq, hdr.tag, Std.bind_ok, Full.Modifiers.namespaceOwner]
      cases a.parent.kind == .moduleDeclaration with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        apply WP.spec_bind (ambient_module_spec all present hdr)
        rintro _ rfl
        cases a.parent.ambientModule <;> exact (WP.spec_ok _).mpr rfl

end modifier_check

end seedbed_typescript.check
