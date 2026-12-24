import Proofs.TypeScript.Parser.FullCheckView
import Proofs.TypeScript.Parser.FullSourceAccess
import Proofs.TypeScript.Parser.FullFileElement
import Spec.TypeScript.Full.CheckSlotsRest
import Proofs.TypeScript.Parser.FullCheckTags
import Spec.TypeScript.Full.CheckRoles
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

def RoleRel (r : Role) (role : String) : Prop := roleKey r.val = some role

def Flags.view (x : Flags) : Full.Flags :=
  ⟨x.ambient, x.optional_chain, x.disallow_in, x.yield_context, x.decorator, x.await_context,
    x.disallow_conditional, x.in_with, x.dynamic, x.import_meta, x.namespace_keyword, x.nested,
    x.global, x.declaration.map DeclarationKind.spec, x.missing⟩

structure HeaderRel (x : Header) (n : Full.Node) : Prop where
  tag : x.tag.view = n.kind
  span : specSpan x.span = n.span
  flags : x.flags.view = n.flags

def eofNode (x : SourceFile) : Full.Node :=
  .mk (specSpan x.last) .endOfFileToken .nil { ambient := x.source_kind.spec.ambient }

def nameNode (n : Node) (stop : Usize) : Full.Node :=
  .mk ⟨n.span.start.val, stop.val⟩ .identifier (.derived .nil) (fullFlags n.context)

inductive Rep (src : Source) (x : SourceFile) : Handle → Full.Node → Prop
  | source {n} (root : x.tree src = some n) : Rep src x .Source n
  | eof : Rep src x .Eof (eofNode x)
  | arena {i n} (means : Means src x.parser i n) : Rep src x (.Arena i) n
  | ambient {i n} (means : Means src x.parser i n) :
      Rep src x (.Virtual i 1#usize) (Full.ambientModifier n)
  | synthetic {i : NodeId} {part : Usize} {v : Full.Node}
      (head : header x (.Virtual i part) ⦃ r => ∃ info, r = some info ∧ HeaderRel info v ⦄)
      (shape : (part.val = 0 ∧ fields v = [⟨"escapedText", .derived .identifier⟩]) ∨
        (1 < part.val ∧ fields v = [])) : Rep src x (.Virtual i part) v

inductive Reach (src : Source) (x : SourceFile) : Full.Node → Prop
  | root {n} (tree : x.tree src = some n) : Reach src x n
  | child {n role m} (prev : Reach src x n) (edge : (role, m) ∈ n.childRoles) : Reach src x m

def At (src : Source) (x : SourceFile) (h : Handle) (n : Full.Node) : Prop :=
  Rep src x h n ∧ Reach src x n

def projection (src : Source) (x : SourceFile) : Projection where
  node := At src x
  role := RoleRel
  suffix h c xs := ∃ n, At src x h n ∧ xs = pending n c.slot.val c.item.val
  first := fun {_ n} node => ⟨n, node, (Full.CheckView.initial n).symm⟩

variable {src : Source} {x : SourceFile} {kind : file.FileKind}
  {f : Full.SourceFile src kind.spec}

theorem root (valid : x.Valid src kind f) : (projection src x).node .Source f.tree :=
  ⟨.source valid.tree, .root valid.tree⟩

theorem root_flags_spec (x : SourceFile) (source : Bool) :
    root_flags x source ⦃ r => r.view =
      { ambient := x.source_kind.spec.ambient
        possiblyContainsDynamicImport := source && x.hints.dynamic
        possiblyContainsImportMeta := source && x.hints.import_meta } ⦄ := by
  cases source <;> simp only [root_flags, SourceFile.kind, file.ambient_eq, Std.bind_ok,
    Bool.false_eq_true, ↓reduceIte, Context.root, context, SourceFile.possibly_contains_import_meta,
    SourceFile.possibly_contains_dynamic_import, WP.spec_ok] <;> rfl

theorem source_header {n : Full.Node} (tree : x.tree src = some n) :
    header x .Source ⦃ r => ∃ info, r = some info ∧ HeaderRel info n ⦄ := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp tree
  unfold header
  rw [SourceFile.span, Std.bind_ok]
  step with root_flags_spec x true as ⟨flags, valid⟩
  exact ⟨_, rfl, rfl, rfl, valid⟩

theorem eof_header (x : SourceFile) :
    header x .Eof ⦃ r => ∃ info, r = some info ∧ HeaderRel info (eofNode x) ⦄ := by
  unfold header
  rw [SourceFile.eof, Std.bind_ok]
  step with root_flags_spec x false as ⟨flags, valid⟩
  exact ⟨_, rfl, rfl, rfl, valid⟩

end seedbed_typescript.parser.full.check_view
