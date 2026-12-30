import Proofs.TypeScript.Check.FullChoiceAttributeCheckBody
import Proofs.TypeScript.Check.FullChoiceImportClauseCheckBody
import Proofs.TypeScript.JavaScript.File
import Proofs.TypeScript.JavaScript.Issue
import Proofs.TypeScript.Parser.FullCheckAdapter
import Proofs.TypeScript.Parser.FullCheckComplete
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript.module_syntax

open Spec.TypeScript check_stack check_view
open Spec.TypeScript.JavaScript
open Modules.Insts

private theorem namespace_clause_eq (t : Tag) :
    namespace_clause t = ok (t.view == .namespaceExport) := by
  cases t <;> rfl

private theorem import_name_eq (t : Tag) : import_name t = ok (t.view == .importSpecifier) := by
  cases t <;> rfl

variable {src : Slice U8} {x : source_file.SourceFile} {h : Handle} {n : Full.Node}

private theorem declaration_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n) :
    declaration x h info.tag ⦃ r =>
      r.val = ((ModuleSyntax.declaration n).issue (specSpan info.span)).priority ⦄ := by
  simp only [declaration, ModuleSyntax.declaration, check.attribute_check.importing_eq, hdr.tag,
    Std.bind_ok, IMPORT_TYPE, EXPORT_STAR, EXPORT_NAMESPACE, EXPORT_NAMED]
  cases n.kind == .importDeclaration with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 55#usize) (role := "exportClause") all node rfl)
    intro got found
    generalize n.atRole "exportClause" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some key v good =>
      simp only [namespace_clause_eq, good.tag, Std.bind_ok]
      cases v.kind == .namespaceExport <;> exact (WP.spec_ok _).mpr rfl

private theorem specifier_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n) :
    specifier x h info.tag ⦃ r =>
      r.val = ((ModuleSyntax.specifier n).issue (specSpan info.span)).priority ⦄ := by
  rw [specifier, ModuleSyntax.specifier]
  apply WP.spec_bind (check.signatures.has_spec (key := 46#usize) (role := "propertyName")
    all node rfl)
  rintro _ rfl
  simp only [import_name_eq, hdr.tag, Std.bind_ok, IMPORT_NAME, IMPORT_ALIAS, EXPORT_NAME, EXPORT_ALIAS]
  cases n.kind == .importSpecifier <;> cases n.hasRole "propertyName" <;>
    exact (WP.spec_ok _).mpr rfl

private theorem issue_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : List Full.Ancestor) :
    issue x h info ⦃ r => BestRel r (ModuleSyntax.atVisit ⟨n, path⟩) ⦄ := by
  rw [issue, ModuleSyntax.atVisit]
  dsimp only
  apply WP.spec_bind (check.attribute_check.type_only_spec all node info.tag hdr.tag)
  rintro _ rfl
  rw [← hdr.span]
  cases n.typeOnlyModule with
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (declaration_spec all node hdr)
    intro p hp
    exact (WP.spec_ok _).mpr (module_winner _ _ p hp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (check.import_clause_check.marked_spec all node hdr)
    rintro _ rfl
    cases Full.typeSpecifier n with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (specifier_spec all node hdr)
      intro p hp
      exact (WP.spec_ok _).mpr (module_winner _ _ p hp)

private def ops (x : source_file.SourceFile) : Operations :=
  ⟨Seedbed_typescriptParserFullCheck_stackView.next ⟨x⟩,
   Seedbed_typescriptParserFullCheck_stackView.visit ⟨x⟩⟩

private theorem sound (all : Complete (specSource src) x) :
    Sound (ops x) (projection (specSource src) x)
      ModuleSyntax.step (fun _ => True) JavaScript.checkAlternatives := by
  constructor
  · intro h n c xs node suffix
    exact check_view.next_spec all node suffix
  · intro h n s fs b a node _ best _
    change Seedbed_typescriptParserFullCheck_stackView.visit ⟨x⟩ h s b ⦃ r => BestRel r.best
      (ModuleSyntax.step a ⟨n, Full.CheckCursor.path fs⟩) ∧ True ⦄
    rw [Seedbed_typescriptParserFullCheck_stackView.visit]
    apply WP.spec_bind (all.header node)
    rintro _ ⟨info, rfl, hdr⟩
    dsimp only
    apply WP.spec_bind (issue_spec all node hdr (Full.CheckCursor.path fs))
    intro hit found
    apply WP.spec_bind (earlier_for_spec best found)
    intro r win
    exact (WP.spec_ok _).mpr ⟨win, trivial⟩

theorem javascript_module_run_spec (src : Slice U8) (x : source.SourceFile) (limit : Usize)
    (root : Full.Node) (tree : x.tree (specSource src) = some root) :
    run x limit ⦃ r => PostFor JavaScript.checkAlternatives limit.val
      (root.visits []) (ModuleSyntax.check root) r ⦄ := by
  obtain ⟨loop, unroll, eq⟩ := walk_generates
    Seedbed_typescriptParserFullCheck_stackView ⟨x.storage⟩ limit
  rw [run, eq]
  exact module_walk unroll (sound (complete (specSource src) x.storage)) trivial
    ⟨.source tree, .root tree⟩

end seedbed_typescript.parser.full.javascript.module_syntax
