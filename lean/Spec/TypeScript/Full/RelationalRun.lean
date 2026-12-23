import Spec.TypeScript.Full.RelationalStep

namespace Spec.TypeScript.Full

open Initial

abbrev relationalRest (src : Source) (ctx : Context) (d : Nat) (child : Nat → Reply Node)
    (left : Node) (pos fuel : Nat) : Reply Node :=
  operatorRest src ctx d (relationalOps ctx.flags.allowIn) child left pos fuel

abbrev relationalReply (src : Source) (ctx : Context) (pos d : Nat) (child : Nat → Reply Node) :
    Reply Node :=
  operatorReply src ctx pos d ⟨"operand", by decide⟩ (relationalOps ctx.flags.allowIn) child

variable {src : Source} {ctx : Context} {pos d : Nat} {child : Nat → Reply Node}
  {left : Node} {extra : Rule → Bool}

theorem relationalRest_succ (progress : ArrayProgress src child) (fuel : Nat) :
    relationalRest src ctx d child left pos (fuel + 1) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        match (relationalOps ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) with
        | none =>
          match relationalIssue d t with
          | none => .hit left pos {}
          | some why => .fail why
        | some op =>
          if op.op.escaped t then .fail (.syntaxError t.span.start)
          else
            match cutReply t.span.stop (child t.span.stop) with
            | .fail why => .fail why
            | .hit v q first =>
              prependReply ⟨t :: first.tokens, ⟨.relational, op.label.val, pos, q⟩ :: first.marks⟩
                (relationalRest src ctx d child (Node.binary ctx left op.op t.span v) q fuel) := by
  unfold relationalRest
  rw [operatorRest_succ progress fuel]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    cases (relationalOps ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) <;> rfl

theorem run_incremental_relational (d : Nat) (on : extra .relational = true)
    (off : extra .type = false) :
    run (incremental extra) src (d + 1) .relational ctx pos =
      relationalReply src ctx pos d (run (incremental extra) src d .shift ctx) := by
  rw [run, incremental_step (body := relational) on rfl]
  change eval src (run (incremental extra) src d) ctx pos relational = _
  rw [relational_eq, eval_foldLeft, eval_tag, ite_eq_left (by rfl), eval_ref]
  simp only [eval_many, eval_relationalStep off, relationalReply, operatorReply, operatorRest]

end Spec.TypeScript.Full
