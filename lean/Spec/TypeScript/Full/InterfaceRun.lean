import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeDeclarationLead
import Spec.TypeScript.Full.DecoratorListRun

namespace Spec.TypeScript.Full

open Initial

def optionalHeritage (items : Items Node) : Option (Items Node) :=
  if items.values.isEmpty then none else some items

def interfaceNode (ctx : Context) (lead : Token × Node) (params : Option Delimited)
    (bases : Option (Items Node)) (members : Items Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨lead.1.span.start, stop⟩ .interfaceDeclaration
    (.optionalMany none (.child lead.2 (.optionalMany (params.map Delimited.items)
      (.optionalMany bases (.many members .nil)))))

def interfaceClose (src : Read.Input) (ctx : Context) (pos : Nat)
    (lead : Token × Node) (params : Option Delimited) (bases : Option (Items Node))
    (members : Items Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun right stop =>
    .hit (interfaceNode ctx lead params bases members right.span.stop) stop {}

def interfaceMembers (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (lead : Token × Node) (params : Option Delimited) (bases : Option (Items Node)) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftBrace) fun _ start =>
    bindReply (cutReply start (call .type_member_list ctx start)) fun members last =>
      interfaceClose src ctx last lead params bases members

def interfaceRest (src : Read.Input) (ctx : Context) (call : Call Value)
    (lead : Token × Node) (params : Option Delimited) (start pos : Nat)
    (values : List Node) (fuel : Nat) : Reply Node :=
  bindReply (decoratorRest (call .heritage_clause ctx) start pos values fuel) fun bases q =>
    interfaceMembers src ctx q call lead params (optionalHeritage bases)

def interfaceParameters (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (lead : Token × Node) : Reply Node :=
  let call := Read.run (incremental extra) src d
  bindReply (optReply pos (call .type_parameters ctx pos)) fun params p =>
    interfaceRest src ctx call lead params p p [] (src.bytes.length - p + 1)

def interfaceReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) : Reply Node :=
  markReply .interface_declaration "interface" pos
    (bindReply (typeDeclarationLead src ctx pos d .kwInterface) fun lead q =>
      interfaceParameters src ctx q d extra lead)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}
  {extra : Rule → Bool}

theorem eval_heritageClauses :
    Doc.eval src.entry src.bytes call ctx pos (heritageClauses (r := r)) =
      bindReply (decoratorRest (call .heritage_clause ctx) pos pos [] (src.bytes.length - pos + 1))
        (fun items stop => .hit (optionalHeritage items) stop {}) := by
  simp only [heritageClauses, Doc.eval_map, Doc.eval_seq, Doc.eval_here, Doc.eval_many, Doc.eval_ref,
    bindReply_assoc, bindReply_pure, decoratorRest]
  cases gather (call .heritage_clause ctx) pos (src.bytes.length - pos + 1) <;> rfl

theorem eval_interfaceDeclaration (d : Nat) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos interfaceDeclaration =
      interfaceReply src ctx pos d extra := by
  rw [interfaceDeclaration, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_typeDeclarationHead (src := src) d (show TokenKind.kwInterface ≠ .eof by decide),
    eval_heritageClauses (src := src), Form.delimited, Doc.eval_map, Doc.eval_cut,
    eval_importRequired (src := src) (k := .leftBrace) (by decide), eval_importRequired (src := src) (k := .rightBrace) (by decide),
    Doc.eval_ref, import_cut_required, bindReply_assoc, bindReply_pure, Enclosed.span, interfaceReply,
    interfaceParameters, interfaceRest, interfaceMembers, interfaceClose, interfaceNode]

theorem run_incremental_interface_declaration (d : Nat)
    (on : extra .interface_declaration = true) :
    Read.run (incremental extra) src (d + 1) .interface_declaration ctx pos =
      interfaceReply src ctx pos d extra := by
  rw [Read.incremental_step (body := interfaceDeclaration) on rfl (by decide), Read.eval]
  exact eval_interfaceDeclaration (src := src) d

end Spec.TypeScript.Full
