import Proofs.TypeScript.Check.FullChoiceModulePlacementMarks
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullModuleReads
import Proofs.TypeScript.Check.FullOperandScan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.module_placement

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceModulePlacement.group

private def Element.of : Full.Kind → Element
  | .importDeclaration | .importEqualsDeclaration => .Import
  | .exportDeclaration => .Export
  | .exportAssignment => .Assignment
  | .moduleDeclaration => .Module
  | _ => .Other

private theorem element_eq (t : Tag) : element t = ok (.of t.view) := by
  cases t <;> simp only [element, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem scope_eq (t : Tag) : scope t = ok (Full.Modules.scope t.view) := by
  cases t <;> rfl

private theorem module_eq (t : Tag) : module t = ok (t.view == .moduleDeclaration) := by
  cases t <;> rfl

private theorem identifier_eq (t : Tag) : identifier t = ok (t.view == .identifier) := by
  cases t <;> rfl

private def pick (n : Full.Node) : Option (Alternative .module_placement) :=
  match Element.of n.kind with
  | .Import => some ⟨"import", by decide⟩
  | .Export => some ⟨"export", by decide⟩
  | .Assignment =>
    if n.slotFlag 1 then some ⟨"assignment", by decide⟩ else some ⟨"default", by decide⟩
  | .Module =>
    if n.ambientModule then some ⟨"module", by decide⟩ else some ⟨"namespace", by decide⟩
  | .Other => none

private theorem pick_eq (n : Full.Node) : Full.misplacedElement n = pick n := by
  rw [Full.misplaced_eq, pick]
  cases n.kind <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem misplaced_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    misplaced src x h info ⦃ r => Found r (Full.Modules.misplaced env n) ⦄ := by
  have head : info.span.start.val = n.span.start := congrArg Span.start hdr.span
  rw [misplaced, Full.Modules.misplaced, pick_eq, pick, ← head]
  apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr .none
  | some span =>
    simp only [element_eq, hdr.tag, Std.bind_ok, Option.map_some, Option.bind_some]
    cases Element.of n.kind with
    | Import => exact report_spec (marks.emit_import_spec _ _ rfl)
    | Export => exact report_spec (marks.emit_export_spec _ _ rfl)
    | Assignment =>
      apply WP.spec_bind (flag_spec all node 1#usize)
      rintro _ rfl
      change (if n.slotFlag 1 then _ else _) ⦃ _ ⦄
      cases n.slotFlag 1 with
      | true => exact report_spec (marks.emit_assignment_spec _ _ rfl)
      | false => exact report_spec (marks.emit_default_spec _ _ rfl)
    | Module =>
      apply WP.spec_bind (modifier_check.ambient_module_spec all node hdr)
      rintro _ rfl
      cases n.ambientModule with
      | true => exact report_spec (marks.emit_module_spec _ _ rfl)
      | false => exact report_spec (marks.emit_namespace_spec _ _ rfl)
    | Other => exact (WP.spec_ok _).mpr .none

private theorem keyword_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n) :
    keyword x h info ⦃ r => (r.map fun s => (⟨"keyword", by decide⟩, specSpan s)) =
      Full.Modules.keyword n ⦄ := by
  have word : info.flags.namespace_keyword = n.flags.namespaceKeyword :=
    congrArg Full.Flags.namespaceKeyword hdr.flags
  have global : info.flags.global = n.flags.globalAugmentation :=
    congrArg Full.Flags.globalAugmentation hdr.flags
  rw [keyword, Full.Modules.keyword]
  simp only [module_eq, hdr.tag, Std.bind_ok, word, global]
  cases n.kind == .moduleDeclaration with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
  cases n.flags.namespaceKeyword with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
  cases n.flags.globalAugmentation with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key v good =>
    simp only [identifier_eq, good.tag, Std.bind_ok]
    rw [Option.bind_some, ← good.span]
    cases v.kind == .identifier <;> exact (WP.spec_ok _).mpr rfl

theorem check_module_placement_ready (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_module_placement src x h info s ⦃ r => Found r
      (Full.ChoiceModulePlacement.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.placementIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [Full.Modules.placement_eq, check_module_placement, Full.Modules.placement]
  apply WP.spec_bind (signatures.owner_spec path)
  intro owner found
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key outer present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨above, rfl, seen⟩
    simp only [scope_eq, seen.tag, Std.bind_ok, Option.bind_some]
    cases Full.Modules.scope outer.kind with
    | false => exact misplaced_spec all node hdr env bytes kind
    | true =>
      apply WP.spec_bind (keyword_spec all node hdr)
      intro got eq
      simp only [↓reduceIte]
      rw [← eq]
      cases got with
      | none => exact (WP.spec_ok _).mpr .none
      | some span => exact report_spec (marks.emit_keyword_spec _ _ rfl)

theorem check_module_placement_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_module_placement src x h info s ⦃ r => Found r
      (Full.ChoiceModulePlacement.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_module_placement_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.module_placement
