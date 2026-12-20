import Proofs.TypeScript.Parser.Choice
import Proofs.TypeScript.Parser.Cut
import Proofs.TypeScript.Parser.Gather

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

def propertyReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply (Node → Node) :=
  let call := run grammar src depth
  bindReply (eval (owner := .left_hand_side) src call ctx pos (tok .dot)) fun _ q =>
  bindReply (eval (owner := .left_hand_side) src call ctx q (Initial.propertyName .normal))
    fun key stop =>
  .hit (fun base => .mk ⟨base.span.start, key.span.stop⟩ (.propertyAccessExpression base key)) stop {}

def callReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply (Node → Node) :=
  let call := run grammar src depth
  bindReply (eval src call ctx pos Initial.callHead) fun head q =>
  bindReply (optReply q (call .expression ctx q)) fun value stop =>
  bindReply (cutReply stop (eval (owner := .left_hand_side) src call ctx stop (tok .rightParen)))
    fun r last =>
  let args := Items.mk ⟨head.2.span.stop, stop⟩ value.toList false
  .hit (fun base => .mk ⟨base.span.start, r.span.stop⟩
    (.callExpression base (head.1.map Initial.Delimited.items) args)) last {}

def suffixReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply (Node → Node) :=
  choiceReply (markReply .left_hand_side "property" pos (propertyReply src ctx depth pos))
    (markReply .left_hand_side "call" pos (callReply src ctx depth pos))

def isJsx (v : Node) : Bool :=
  match v.kind with
  | .jsxSelfClosingElement .. => true
  | _ => false

def suffixesReply (root base : Node) (ans : Reply (List (Node → Node))) : Reply Node :=
  bindReply ans fun rest stop =>
    if isJsx root && (base.span.stop != root.span.stop || !rest.isEmpty) then .fail .miss
    else .hit (rest.foldl (fun x f => f x) base) stop {}

def leftReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  bindReply (markReply .left_hand_side "primary" pos
    (run grammar src depth .primary_expression ctx pos)) fun base q =>
  suffixesReply base base (gather (suffixReply src ctx depth) q (src.length - q + 1))

end seedbed_typescript.parser.postfix
