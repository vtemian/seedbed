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

def interfaceClose (src : Source) (ctx : Context) (pos : Nat)
    (lead : Token × Node) (params : Option Delimited) (bases : Option (Items Node))
    (members : Items Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun right stop =>
    .hit (interfaceNode ctx lead params bases members right.span.stop) stop {}

def interfaceMembers (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (lead : Token × Node) (params : Option Delimited) (bases : Option (Items Node)) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftBrace) fun _ start =>
    bindReply (cutReply start (call .type_member_list ctx start)) fun members last =>
      interfaceClose src ctx last lead params bases members

def interfaceRest (src : Source) (ctx : Context) (call : Call Value)
    (lead : Token × Node) (params : Option Delimited) (start pos : Nat)
    (values : List Node) (fuel : Nat) : Reply Node :=
  bindReply (decoratorRest (call .heritage_clause ctx) start pos values fuel) fun bases q =>
    interfaceMembers src ctx q call lead params (optionalHeritage bases)

def interfaceParameters (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (lead : Token × Node) : Reply Node :=
  let call := run (incremental extra) src d
  bindReply (optReply pos (call .type_parameters ctx pos)) fun params p =>
    interfaceRest src ctx call lead params p p [] (src.length - p + 1)

def interfaceReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) : Reply Node :=
  markReply .interface_declaration "interface" pos
    (bindReply (typeDeclarationLead src ctx pos d .kwInterface) fun lead q =>
      interfaceParameters src ctx q d extra lead)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}
  {extra : Rule → Bool}

theorem eval_heritageClauses :
    eval src call ctx pos (heritageClauses (r := r)) =
      bindReply (decoratorRest (call .heritage_clause ctx) pos pos [] (src.length - pos + 1))
        (fun items stop => .hit (optionalHeritage items) stop {}) := by
  simp only [heritageClauses, eval_map, eval_seq, eval_here, eval_many, eval_ref,
    bindReply_assoc, bindReply_pure, decoratorRest]
  cases gather (call .heritage_clause ctx) pos (src.length - pos + 1) <;> rfl

theorem eval_interfaceDeclaration (d : Nat) :
    eval src (run (incremental extra) src d) ctx pos interfaceDeclaration =
      interfaceReply src ctx pos d extra := by
  rw [interfaceDeclaration, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_typeDeclarationHead d (show TokenKind.kwInterface ≠ .eof by decide),
    eval_heritageClauses, Form.delimited, eval_map, eval_cut,
    eval_importRequired (k := .leftBrace) (by decide), eval_importRequired (k := .rightBrace) (by decide),
    eval_ref, import_cut_required, bindReply_assoc, bindReply_pure, Enclosed.span, interfaceReply,
    interfaceParameters, interfaceRest, interfaceMembers, interfaceClose, interfaceNode]

theorem run_incremental_interface_declaration (d : Nat)
    (on : extra .interface_declaration = true) :
    run (incremental extra) src (d + 1) .interface_declaration ctx pos =
      interfaceReply src ctx pos d extra := by
  rw [run, incremental_step (body := interfaceDeclaration) on rfl]
  exact eval_interfaceDeclaration d

end Spec.TypeScript.Full
