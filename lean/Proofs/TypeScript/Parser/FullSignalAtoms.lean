import Proofs.TypeScript.Parser.FullSignalRows
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

def tokenTag (k : token.TokenKind) : Tag :=
  match k with
  | .KwExport => .ExportWord
  | .KwDeclare => .DeclareWord
  | _ => .Plain

theorem token_eq (a : Bool) (k : token.TokenKind) :
    token a k = ok (pureRow .zero a (tokenTag k)) := by
  cases k <;> simp only [token, empty_eq, ordinary_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

def identityRow (src : Source) (span : Span) (a : Bool) : Row :=
  let word := replayName src span.start span.stop
  let k := if word == some (Initial.ascii "this") then Tag.ThisName
    else if word == some (Initial.ascii "meta") then .MetaName
    else if word == some (Initial.ascii "defer") then .DeferName else .Identifier
  pureRow { Flow.zero with possible := word == some (Initial.ascii "await") } a k

theorem identifier_eq (src : Slice U8) (span : text.Span) (a : Bool) :
    identifier src span a = ok (identityRow (specSource src) (specSpan span) a) := by
  simp only [identifier, identityRow, specSpan, spells_eq, Word.text, Std.bind_ok, ordinary_eq, empty_eq]
  by_cases h : replayName (specSource src) span.start.val span.stop.val = some (Initial.ascii "this") <;>
    by_cases g : replayName (specSource src) span.start.val span.stop.val = some (Initial.ascii "meta") <;>
    by_cases d : replayName (specSource src) span.start.val span.stop.val = some (Initial.ascii "defer") <;>
    simp [h, g, d, pureRow, show Initial.ascii "meta" ≠ Initial.ascii "this" by decide,
      show Initial.ascii "defer" ≠ Initial.ascii "meta" by decide,
      show Initial.ascii "defer" ≠ Initial.ascii "this" by decide]

def localHint (src : Source) (mode : Mode) (stop : Nat) (k : TokenKind)
    (deferred : Bool) : file_hints.Hints :=
  if k = .kwImport then
    if deferred then ⟨Full.deferCall src mode stop, false⟩ else ⟨false, true⟩
  else ⟨false, false⟩

def metaRow (src : Source) (n : full.Node) (id : NodeId) (k : token.TokenKind) (r : Row) : Row :=
  let deferred := decide (r.tag.view = .deferName)
  let here := if specTokenKind k = .kwImport ∧ r.tag.view = .metaName then some id else none
  let root : Flow := ⟨here, false,
    localHint src .ts n.span.stop.val (specTokenKind k) deferred,
    localHint src .tsx n.span.stop.val (specTokenKind k) deferred⟩
  pureRow (root.combine r.useChild) n.context.await_context

theorem meta_property_eq (src : Slice U8) (n : full.Node) (id : NodeId)
    (k : token.TokenKind) (r : Row) :
    meta_property src n id k r = ok (metaRow (specSource src) n id k r) := by
  simp only [meta_property, empty_eq, child_eq, kind_eq, Std.bind_ok, ordinary_eq, join_eq,
    show specTokenKind .KwImport = .kwImport by rfl]
  by_cases kw : specTokenKind k = .kwImport
  · simp only [kw, decide_true, ↓reduceIte]
    cases r with
    | mk _ _ label _ _ _ _ =>
      cases label <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
        file_hints.defer_eq, metaRow, localHint, kw] <;> rfl
  · simp [metaRow, localHint, kw, Flow.zero]

def paramRow (a : Bool) (m tail : Flow) (yes : Bool) : Row :=
  ⟨{ m.combine tail with possible := yes && (m.combine tail).possible },
    tail, .Plain, a, true, yes, false⟩

theorem parameter_eq (a : Bool) (m tail : Flow) (yes : Bool) :
    parameter a m tail yes = ok (paramRow a m tail yes) := by
  rw [parameter, join_eq, Std.bind_ok]
  cases yes <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ordinary_eq] <;> rfl

def addMember (mods : Flow) (r : Row) : Row :=
  { r with tree := ⟨mods.meta <|> r.tree.meta, (r.accepts && mods.possible) || r.tree.possible,
      mods.ts.combine r.tree.ts, mods.tsx.combine r.tree.tsx⟩ }

theorem member_eq (mods : Flow) (r : Row) : member mods r = ok (addMember mods r) := by
  simp only [member, first_eq, file_hints.merge_eq, Std.bind_ok]
  cases r with | mk _ _ _ _ _ a _ =>
    cases mods with | mk _ p _ _ => cases a <;> cases p <;> rfl

def addDecl (row : Row) (decl exported : Bool) : Row :=
  let ambient := decide (row.tag.view = .ambient)
  { row with
    accepts := if ambient && decl then false else row.accepts
    tree := if ambient && decl then freeze row.tree else row.tree
    explicit := if ambient || decide (row.tag.view = .exportable)
      then row.explicit || exported else row.explicit }

theorem modified_eq (t : Table) (ms : Items) (r : Row) :
    modified t ms r = ok (addDecl (addMember (bundle t ms) r)
      (ms.values.val.any fun i => finds true (lookup t i).tag.view)
      (ms.values.val.any fun i => finds false (lookup t i).tag.view)) := by
  simp only [modified, at_items, member_eq, at_has, Std.bind_ok]
  cases r with
  | mk tree tail tag a p c e =>
    generalize ms.values.val.any (fun i => finds true (lookup t i).tag.view) = decl
    generalize ms.values.val.any (fun i => finds false (lookup t i).tag.view) = exported
    cases tag <;> simp only [Std.bind_ok, addMember]
    all_goals
      cases e <;> cases decl <;>
        simp [Std.bind_ok, addDecl, Tag.view, freeze]

end seedbed_typescript.parser.full.file_module
