import Proofs.TypeScript.Parser.FullSignalWord
import Proofs.TypeScript.Parser.FullHintValue
import Spec.TypeScript.Full.FileFields
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

abbrev ReadFlow := Full.FileSignal.Flow (Option Full.Node)
abbrev ReadRow := Full.FileSignal.Row (Option Full.Node)
abbrev ReadTag := Full.FileSignal.Tag

def Tag.view : Tag → ReadTag
  | .Plain => .plain
  | .Identifier => .identifier
  | .MetaName => .metaName
  | .DeferName => .deferName
  | .ThisName => .thisName
  | .External => .external
  | .Ambient => .ambient
  | .Exportable => .exportable
  | .DeclareWord => .declareWord
  | .ExportWord => .exportWord

def Flow.view (out : full.Table) (x : Flow) : ReadFlow :=
  ⟨x.meta.map (resolve out), x.possible, x.ts.view, x.tsx.view⟩

def Row.view (out : full.Table) (x : Row) : ReadRow :=
  ⟨x.tree.view out, x.tail.view out, x.tag.view, x.active, x.passes, x.accepts, x.explicit⟩

def Flow.zero : Flow := ⟨none, false, ⟨false, false⟩, ⟨false, false⟩⟩

def Flow.combine (a b : Flow) : Flow :=
  ⟨a.meta <|> b.meta, a.possible || b.possible, a.ts.combine b.ts, a.tsx.combine b.tsx⟩

def Row.useChild (r : Row) : Flow := { r.tree with possible := r.passes && r.tree.possible }
def Row.useName (r : Row) : Flow :=
  { r.tree with possible := r.passes && !r.tag.view.isName && r.tree.possible }
def Row.useBody (r : Row) : Flow := { r.tree with possible := false }

def Flow.markImport (x : Flow) : Flow :=
  { x with ts := { x.ts with dynamic := true }, tsx := { x.tsx with dynamic := true } }

theorem imported_eq (x : Flow) : imported x = ok x.markImport := rfl

theorem view_imported (out : full.Table) (x : Flow) :
    x.markImport.view out = { x.view out with
      ts := { (x.view out).ts with dynamic := true }
      tsx := { (x.view out).tsx with dynamic := true } } := rfl

theorem first_eq (a b : Option NodeId) : first a b = ok (a <|> b) := by
  cases a <;> rfl

theorem empty_eq : empty = ok Flow.zero := by
  rw [empty, file_hints.empty_eq, Std.bind_ok]
  rfl

theorem join_eq (a b : Flow) : join a b = ok (a.combine b) := by
  cases a with
  | mk m p x y =>
    cases p <;> simp only [join, first_eq, Std.bind_ok, file_hints.merge_eq, Flow.combine,
      Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem child_eq (r : Row) : child r = ok r.useChild := by
  cases r with | mk _ _ _ _ p _ _ => cases p <;> rfl

theorem masked_eq (r : Row) : masked r = ok r.useName := by
  cases r with | mk _ _ tag _ p _ _ => cases tag <;> cases p <;> simp only [masked, Std.bind_ok] <;> rfl

theorem hidden_eq (r : Row) : hidden r = ok r.useBody := rfl

theorem view_first (out : full.Table) (a b : Option NodeId) :
    (a <|> b).map (resolve out) = (a.map (resolve out) <|> b.map (resolve out)) := by
  cases a <;> rfl

theorem view_zero (out : full.Table) : Flow.zero.view out = .empty := rfl

theorem view_join (out : full.Table) (a b : Flow) :
    (a.combine b).view out = (a.view out).join (b.view out) := by
  simp only [Flow.view, Flow.combine, Full.FileSignal.Flow.join, view_first,
    file_hints.Hints.view_combine]

theorem view_child (out : full.Table) (r : Row) :
    r.useChild.view out = (r.view out).child := rfl

theorem view_name (out : full.Table) (r : Row) :
    r.useName.view out = (r.view out).masked := rfl

theorem view_body (out : full.Table) (r : Row) :
    r.useBody.view out = (r.view out).hidden := rfl

def pureRow (x : Flow) (active : Bool) (tag : Tag := .Plain) (passes := true)
    (accepts := true) (explicit := false) : Row :=
  ⟨x, .zero, tag, active, passes, accepts, explicit⟩

def freeze (f : Flow) : Flow := { f with possible := false }

theorem ordinary_eq (a : Bool) (f : Flow) : ordinary a f = ok (pureRow f a) := by
  rw [ordinary, empty_eq, Std.bind_ok]
  rfl

theorem blocked_eq (a : Bool) (f : Flow) :
    blocked a f = ok (pureRow (freeze f) a .Plain true false) := by
  rw [blocked, ordinary_eq, Std.bind_ok]
  rfl

theorem direct_eq (a : Bool) (f : Flow) :
    direct a f = ok (pureRow (freeze f) a .Plain true false true) := by
  rw [direct, blocked_eq, Std.bind_ok]
  rfl

theorem declaration_eq (a : Bool) (f : Flow) :
    declaration a f = ok (pureRow (freeze f) a .Exportable true false) := by
  rw [declaration, blocked_eq, Std.bind_ok]
  rfl

theorem declared_eq (a : Bool) (f : Flow) : declared a f = ok (pureRow f a .Ambient) := by
  rw [declared, ordinary_eq, Std.bind_ok]
  rfl

theorem boundary_eq (a : Bool) (f : Flow) : boundary a f = ok (pureRow f a .Plain false) := by
  rw [boundary, ordinary_eq, Std.bind_ok]
  rfl

theorem method_eq (a : Bool) (f : Flow) (b : Option NodeId) :
    method a f b = ok (pureRow (if b.isSome then f else freeze f) a .Plain true b.isSome) := by
  cases b <;> simp only [method, blocked_eq, ordinary_eq] <;> rfl

theorem view_row (out : full.Table) (f : Flow) (a : Bool) (k : Tag) (p c e : Bool) :
    (pureRow f a k p c e).view out = ⟨f.view out, .empty, k.view, a, p, c, e⟩ := rfl

theorem view_freeze (out : full.Table) (f : Flow) :
    (freeze f).view out = { f.view out with possible := false } := rfl

end seedbed_typescript.parser.full.file_module
