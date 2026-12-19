import Proofs.TypeScript.Parser.SequenceEval

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

def commaTypeReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply (Token × Node) :=
  eval (owner := .type_arguments) src (run grammar src depth) ctx pos (tok .comma ⋄ .ref .type)

def collected (start : Nat) (done : List Node) (ans : Reply (List (Token × Node))) :
    Reply (Initial.Items Node) :=
  bindReply ans fun rest stop =>
    .hit ⟨⟨start, stop⟩, done ++ rest.map Prod.snd, false⟩ stop {}

def typeItemsReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply (Initial.Items Node) :=
  bindReply (run grammar src depth .type ctx pos) fun v q =>
    collected pos [v] (gather (commaTypeReply src ctx depth) q (src.length - q + 1))

def typeArgumentsReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Initial.Delimited :=
  let call := run grammar src depth
  bindReply (eval (owner := .type_arguments) src call ctx pos (.tok .typeDelimiter .less))
    fun left q =>
  bindReply (typeItemsReply src ctx depth q) fun items stop =>
  bindReply (eval (owner := .type_arguments) src call ctx stop (.tok .typeDelimiter .greater))
    fun right last =>
  .hit ⟨⟨left.span.start, right.span.stop⟩, items⟩ last {}

private theorem eval_many {r : Rule} {α : Type} (src : Source) (call : Call Value)
    (ctx : Context) (pos : Nat) (a : Body r α) :
    eval src call ctx pos (.many a) =
    gather (fun q => eval src call ctx q a) pos (src.length - pos + 1) := by rw [eval]

theorem run_type_arguments (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .type_arguments ctx pos =
      markReply .type_arguments "list" pos (typeArgumentsReply src ctx depth pos) := by
  change eval (owner := .type_arguments) src (run grammar src depth) ctx pos
    (.tag ⟨"list", by decide⟩
      (.map (fun (left, first, rest, stop, right) =>
        Initial.Delimited.mk ⟨left.span.start, right.span.stop⟩
          ⟨⟨left.span.stop, stop⟩, first :: rest.map Prod.snd, false⟩)
        (.tok .typeDelimiter .less ⋄ .ref .type ⋄ .many (tok .comma ⋄ .ref .type) ⋄
          .here ⋄ .tok .typeDelimiter .greater))) = _
  rw [eval_tag, ite_eq_left (by rfl)]
  simp only [typeArgumentsReply, typeItemsReply, collected, eval_map, eval_seq, eval_ref,
    eval_here, bindReply_assoc, bindReply_pure]
  rw [eval]
  cases scan src pos .typeDelimiter ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    split
    · simp only [eval_many]
      rfl
    · rfl

end seedbed_typescript.parser.types
