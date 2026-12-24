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
    else if word == some (Initial.ascii "meta") then .MetaName else .Identifier
  pureRow ⟨none, word == some (Initial.ascii "await")⟩ a k

theorem identifier_eq (src : Slice U8) (span : text.Span) (a : Bool) :
    identifier src span a = ok (identityRow (specSource src) (specSpan span) a) := by
  simp only [identifier, identityRow, specSpan, spells_eq, Word.text, Std.bind_ok, ordinary_eq]
  by_cases h : replayName (specSource src) span.start.val span.stop.val = some (Initial.ascii "this") <;>
    by_cases g : replayName (specSource src) span.start.val span.stop.val = some (Initial.ascii "meta") <;>
    simp [h, g, pureRow, show Initial.ascii "meta" ≠ Initial.ascii "this" by decide]

def metaRow (a : Bool) (id : NodeId) (k : token.TokenKind) (r : Row) : Row :=
  let flow := if specTokenKind k = .kwImport ∧ r.tag.view = .metaName
    then { r.useChild with «meta» := some id } else r.useChild
  pureRow flow a

theorem meta_property_eq (a : Bool) (id : NodeId) (k : token.TokenKind) (r : Row) :
    meta_property a id k r = ok (metaRow a id k r) := by
  simp only [meta_property, metaRow, child_eq, kind_eq, Std.bind_ok, ordinary_eq,
    show specTokenKind .KwImport = .kwImport by rfl]
  by_cases kw : specTokenKind k = .kwImport
  · simp only [kw, decide_true, true_and, ↓reduceIte]
    cases r with | mk _ _ label _ _ _ _ =>
      cases label <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · simp [kw]

def paramRow (a : Bool) (m tail : Flow) (yes : Bool) : Row :=
  ⟨⟨(m.combine tail).meta, yes && (m.combine tail).possible⟩, tail, .Plain, a, true, yes, false⟩

theorem parameter_eq (a : Bool) (m tail : Flow) (yes : Bool) :
    parameter a m tail yes = ok (paramRow a m tail yes) := by
  rw [parameter, join_eq, Std.bind_ok]
  cases yes <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ordinary_eq] <;> rfl

def addMember (mods : Flow) (r : Row) : Row :=
  { r with tree := ⟨mods.meta <|> r.tree.meta, (r.accepts && mods.possible) || r.tree.possible⟩ }

theorem member_eq (mods : Flow) (r : Row) : member mods r = ok (addMember mods r) := by
  simp only [member, first_eq, Std.bind_ok]
  cases r with | mk _ _ _ _ _ a _ =>
    cases mods with | mk _ p => cases a <;> cases p <;> rfl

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
