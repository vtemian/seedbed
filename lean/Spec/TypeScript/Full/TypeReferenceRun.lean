import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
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

def namedTypeArguments (src : Read.Input) (ctx : Context) (query : Bool) (pos : Nat)
    (child : Reply Delimited) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if namedTypeAttach query t then child else .fail .miss

def namedTypeFinish (ctx : Context) (query : Bool) (start : Nat) (name : Node)
    (pos : Nat) (first : Derivation) (child : Reply Delimited) : Reply Node :=
  let owner := if query then Rule.type_query else Rule.type_reference
  match optReply pos (markReply owner "arguments" pos child) with
  | .fail why => .fail why
  | .hit args stop tr => .hit (namedTypeNode ctx query start name args stop) stop (first.append tr)

def typeReferenceReply (src : Read.Input) (ctx : Context) (pos d : Nat)
    (args : Nat → Reply Delimited) : Reply Node :=
  match Read.run grammar src d .entity_name ctx pos with
  | .fail why => .fail why
  | .hit name q first =>
    namedTypeFinish ctx false name.span.start name q
      { first with marks := ⟨.type_reference, "entity", pos, q⟩ :: first.marks }
      (namedTypeArguments src ctx false q (args q))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem incremental_entity_name :
    Read.run (incremental extra) src d .entity_name = Read.run grammar src d .entity_name := by
  simp only [Read.incremental_available (r := .entity_name) rfl]

theorem eval_attachedTypeArguments {r : Rule} (label : Alternative r)
    (active : enabled r label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (attachedTypeArguments label) =
      markReply r label.val pos
        (namedTypeArguments src ctx false pos (call .type_arguments ctx pos)) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [attachedTypeArguments, Doc.eval_tag, ite_eq_left active]
    simp [namedTypeArguments, hs, Doc.eval, markReply]
  | ok t =>
    rw [attachedTypeArguments_result label active hs]
    cases hb : t.precedingLineBreak <;> simp [namedTypeArguments, hs, namedTypeAttach, hb, markReply]

theorem run_incremental_type_reference (d : Nat) (on : extra .type_reference = true) :
    Read.run (incremental extra) src (d + 1) .type_reference ctx pos =
      typeReferenceReply src ctx pos d (Read.run (incremental extra) src d .type_arguments ctx) := by
  rw [Read.incremental_step (body := typeReference) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typeReference = _
  rw [typeReference, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    incremental_entity_name, typeReferenceReply]
  cases Read.run grammar src d .entity_name ctx pos with
  | fail => rfl
  | hit name q first =>
    rw [markReply]
    simp only [Doc.eval_seq, Doc.eval_opt, eval_attachedTypeArguments (src := src) (r := .type_reference)
      ⟨"arguments", by decide⟩ (by rfl), Doc.eval_here, namedTypeFinish, Bool.false_eq_true, ↓reduceIte]
    cases optReply q (markReply .type_reference "arguments" q
        (namedTypeArguments src ctx false q (Read.run (incremental extra) src d .type_arguments ctx q))) <;>
      simp [bindReply, namedTypeNode, Node.reference, Derivation.append]

end Spec.TypeScript.Full
