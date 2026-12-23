import Spec.TypeScript.Full.EntityCursor
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeReferenceEval

namespace Spec.TypeScript.Full

open Initial

def namedTypeNode (ctx : Context) (query : Bool) (start : Nat) (name : Node)
    (args : Option Delimited) (stop : Nat) : Node :=
  if query then
    .inContext ctx ⟨start, stop⟩ .typeQuery (.child name (.optionalMany (args.map Delimited.items) .nil))
  else
    .inContext ctx ⟨start, stop⟩ .typeReference (.child name (.optionalMany (args.map Delimited.items) .nil))

def namedTypeAttach (query : Bool) (t : Token) : Bool :=
  !t.precedingLineBreak && (!query || t.kind == .less)

def namedTypeArguments (src : Source) (ctx : Context) (query : Bool) (pos : Nat)
    (child : Reply Delimited) : Reply Delimited :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if namedTypeAttach query t then child else .fail .miss

def namedTypeFinish (ctx : Context) (query : Bool) (start : Nat) (name : Node)
    (pos : Nat) (first : Derivation) (child : Reply Delimited) : Reply Node :=
  let owner := if query then Rule.type_query else Rule.type_reference
  match optReply pos (markReply owner "arguments" pos child) with
  | .fail why => .fail why
  | .hit args stop tr => .hit (namedTypeNode ctx query start name args stop) stop (first.append tr)

def typeReferenceReply (src : Source) (ctx : Context) (pos d : Nat)
    (args : Nat → Reply Delimited) : Reply Node :=
  match run grammar src d .entity_name ctx pos with
  | .fail why => .fail why
  | .hit name q first =>
    namedTypeFinish ctx false name.span.start name q
      { first with marks := ⟨.type_reference, "entity", pos, q⟩ :: first.marks }
      (namedTypeArguments src ctx false q (args q))

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem incremental_entity_name :
    run (incremental extra) src d .entity_name = run grammar src d .entity_name := by
  simp only [run, incremental_available (r := .entity_name) rfl]

theorem eval_attachedTypeArguments {r : Rule} (label : Alternative r)
    (active : enabled r label ctx = true) :
    eval src call ctx pos (attachedTypeArguments label) =
      markReply r label.val pos
        (namedTypeArguments src ctx false pos (call .type_arguments ctx pos)) := by
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    rw [attachedTypeArguments, eval_tag, ite_eq_left active]
    simp [namedTypeArguments, hs, eval, markReply]
  | ok t =>
    rw [attachedTypeArguments_result label active hs]
    cases hb : t.precedingLineBreak <;> simp [namedTypeArguments, hs, namedTypeAttach, hb, markReply]

theorem run_incremental_type_reference (d : Nat) (on : extra .type_reference = true) :
    run (incremental extra) src (d + 1) .type_reference ctx pos =
      typeReferenceReply src ctx pos d (run (incremental extra) src d .type_arguments ctx) := by
  rw [run, incremental_step (body := typeReference) on rfl]
  change eval src (run (incremental extra) src d) ctx pos typeReference = _
  rw [typeReference, eval_mapWithContext, eval, eval_tag, ite_eq_left (by rfl), eval_ref,
    incremental_entity_name, typeReferenceReply]
  cases run grammar src d .entity_name ctx pos with
  | fail => rfl
  | hit name q first =>
    rw [markReply]
    simp only [eval_seq, eval_opt, eval_attachedTypeArguments (r := .type_reference)
      ⟨"arguments", by decide⟩ (by rfl), eval_here, namedTypeFinish, Bool.false_eq_true, ↓reduceIte]
    cases optReply q (markReply .type_reference "arguments" q
        (namedTypeArguments src ctx false q (run (incremental extra) src d .type_arguments ctx q))) <;>
      simp [bindReply, namedTypeNode, Node.reference, Derivation.append]

end Spec.TypeScript.Full
