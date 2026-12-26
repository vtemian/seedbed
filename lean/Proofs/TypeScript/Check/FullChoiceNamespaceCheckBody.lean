import Proofs.TypeScript.Check.FullChoiceNamespaceCheckMarks
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullModuleReads
import Proofs.TypeScript.Check.FullLoopAwait
import Proofs.TypeScript.Parser.FullFileElement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.namespace_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceNamespaceCheck.group

private theorem global_export_eq (t : Tag) :
    global_export t = ok (t.view == .namespaceExportDeclaration) := by
  cases t <;> rfl

private theorem source_file_eq (t : Tag) : source_file t = ok (t.view == .sourceFile) := by
  cases t <;> rfl

private theorem module_block_eq (t : Tag) : module_block t = ok (t.view == .moduleBlock) := by
  cases t <;> rfl

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

private theorem export_eq (t : Tag) : «export» t = ok (t.view == .exportDeclaration) := by
  cases t <;> rfl

private theorem assignment_eq (t : Tag) : assignment t = ok (t.view == .exportAssignment) := by
  cases t <;> rfl

private theorem named_eq (t : Tag) : named t = ok (t.view == .namedExports) := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem global_spec {info : Header} (hdr : HeaderRel info n) (outer : Tag)
    (parent : Full.Node) (above : outer.view = parent.kind) (env : Full.CheckEnv)
    (kind : x.source_kind.spec = env.kind) (external : x.external.isSome = env.externalModule) :
    global x outer info ⦃ r => Found r (Full.Modules.global env n parent) ⦄ := by
  rw [global, Full.Modules.global, ← kind, ← external]
  simp only [source_file_eq, above, Std.bind_ok, SourceFile.indicator, SourceFile.kind,
    parser.full.file.ambient_eq]
  cases parent.kind == .sourceFile with
  | false => exact report_spec (marks.emit_nested_spec _ _ hdr.span)
  | true =>
    cases x.external with
    | none => exact report_spec (marks.emit_script_spec _ _ hdr.span)
    | some =>
      cases x.source_kind.spec.ambient with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_declaration_spec _ _ hdr.span)

private theorem external_spec (all : Complete src x) {k : Handle} {source : Full.Node}
    (present : At src x k source) {info : Header} (hdr : HeaderRel info n) :
    external x k info.tag ⦃ r => Found r (Full.Modules.external n source) ⦄ := by
  rw [external, Full.Modules.external]
  apply WP.spec_bind (all.header present)
  rintro _ ⟨word, rfl, good⟩
  simp only [text_eq, export_eq, good.tag, hdr.tag, Std.bind_ok]
  cases source.kind == .stringLiteral with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    cases n.kind == .exportDeclaration with
    | true => exact report_spec (marks.emit_reexport_spec _ _ good.span)
    | false => exact report_spec (marks.emit_external_import_spec _ _ good.span)

private theorem local_spec (all : Complete src x) (node : At src x h n) {info : Header}
    (hdr : HeaderRel info n) :
    «local» x h info ⦃ r => Found r (Full.Modules.exported n) ⦄ := by
  rw [«local», Full.Modules.exported, signatures.ambient_eq hdr]
  cases n.flags.ambient with
  | true => exact (WP.spec_ok _).mpr .none
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (signatures.has_spec (key := 51#usize) (role := "moduleSpecifier")
      all node rfl)
    rintro _ rfl
    cases n.hasRole "moduleSpecifier" with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (roles.read_spec (key := 55#usize) (role := "exportClause") all node rfl)
      intro got found
      generalize n.atRole "exportClause" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | @some key v good =>
        simp only [named_eq, good.tag, Std.bind_ok, Option.bind_some]
        cases v.kind == .namedExports with
        | false => exact (WP.spec_ok _).mpr .none
        | true => exact report_spec (marks.emit_local_export_spec _ _ hdr.span)

private theorem member_spec (all : Complete src x) (node : At src x h n) {info : Header}
    (hdr : HeaderRel info n) :
    member x h info ⦃ r => Found r (Full.Modules.member n) ⦄ := by
  rw [member, Full.Modules.member]
  apply WP.spec_bind (external.specifier_spec all node hdr)
  intro got found
  generalize n.externalSpecifier = value at found ⊢
  cases found with
  | some present => exact external_spec all present hdr
  | none =>
    simp only [export_eq, assignment_eq, hdr.tag, Std.bind_ok]
    cases n.kind == .exportDeclaration with
    | true => exact local_spec all node hdr
    | false =>
      cases n.kind == .exportAssignment with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (module_placement.flag_spec all node 1#usize)
        rintro _ rfl
        change (if n.slotFlag 1 then _ else _) ⦃ _ ⦄
        cases n.slotFlag 1 with
        | true => exact report_spec (marks.emit_assignment_spec _ _ hdr.span)
        | false => exact report_spec (marks.emit_default_spec _ _ hdr.span)

theorem check_namespace_check_ready {bytes : Slice U8} (all : Complete src x)
    (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection src x).Path s fs) (env : Full.CheckEnv)
    (kind : x.source_kind.spec = env.kind) (external : x.external.isSome = env.externalModule) :
    check_namespace_check bytes x h info s ⦃ r => Found r
      (Full.ChoiceNamespaceCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.namespaceIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [Full.Modules.namespace_eq, check_namespace_check]
  apply WP.spec_bind (container.owner_spec all path 0#usize)
  intro owner above
  have inner := modifier_check.in_namespace_spec all path 1#usize
  change _ = (Full.CheckCursor.path fs).head?.map (·.parent.kind) at above
  change _ ⦃ r => r = Full.Modifiers.namespaceOwner ((Full.CheckCursor.path fs).drop 1) ⦄ at inner
  generalize Full.CheckCursor.path fs = up at above inner ⊢
  cases up with
  | nil =>
    cases owner with
    | none => exact (WP.spec_ok _).mpr .none
    | some => cases above
  | cons a outer =>
    cases owner with
    | none => cases above
    | some tag =>
      have eq : tag.view = a.parent.kind := Option.some.inj above
      rw [Full.Modules.namespaceSteps]
      simp only [global_export_eq, module_block_eq, hdr.tag, eq, Std.bind_ok]
      cases n.kind == .namespaceExportDeclaration with
      | true => exact global_spec hdr tag a.parent eq env kind external
      | false =>
        cases a.parent.kind == .moduleBlock with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          apply WP.spec_bind inner
          rintro _ rfl
          change (if Full.Modifiers.namespaceOwner outer then _ else _) ⦃ _ ⦄
          cases Full.Modifiers.namespaceOwner outer with
          | false => exact (WP.spec_ok _).mpr .none
          | true => exact member_spec all node hdr

theorem check_namespace_check_using {src : Slice U8} {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_namespace_check src x h info s ⦃ r => Found r
      (Full.ChoiceNamespaceCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_namespace_check_ready (complete_file valid) incoming hdr path f.env
    (congrArg parser.full.file.FileKind.spec valid.fileKind) valid.external_eq

end seedbed_typescript.check.namespace_check
