import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.RelationalStep

namespace Spec.TypeScript.Full

open Initial

abbrev relationalRest (src : Read.Input) (ctx : Context) (d : Nat) (child : Nat → Reply Node)
    (left : Node) (pos fuel : Nat) (extra : Rule → Bool := driverRules) : Reply Node :=
  operatorRest src ctx d (relationalOps ctx.flags.allowIn) child left pos fuel extra

abbrev relationalReply (src : Read.Input) (ctx : Context) (pos d : Nat) (child : Nat → Reply Node)
    (extra : Rule → Bool := driverRules) : Reply Node :=
  operatorReply src ctx pos d ⟨"operand", by decide⟩ (relationalOps ctx.flags.allowIn) child extra

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {child : Nat → Reply Node}
  {left : Node} {extra : Rule → Bool}

theorem relationalRest_succ (progress : ArrayProgress src child) (fuel : Nat) :
    relationalRest src ctx d child left pos (fuel + 1) extra =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        match (relationalOps ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) with
        | none =>
          operatorFallback .relational src ctx (Read.run (incremental extra) src d) left pos t
            (fun v q => relationalRest src ctx d child v q fuel extra)
        | some op =>
          if op.op.escaped t then .fail (.syntaxError t.span.start)
          else
            match cutReply t.span.stop (child t.span.stop) with
            | .fail why => .fail why
            | .hit v q first =>
              prependReply ⟨t :: first.tokens, ⟨.relational, op.label.val, pos, q⟩ :: first.marks⟩
                (relationalRest src ctx d child (Node.binary ctx left op.op t.span v) q fuel extra) := by
  unfold relationalRest
  rw [operatorRest_succ progress fuel]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases (relationalOps ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) <;> rfl

theorem run_incremental_relational (d : Nat) (on : extra .relational = true) :
    Read.run (incremental extra) src (d + 1) .relational ctx pos =
      relationalReply src ctx pos d (Read.run (incremental extra) src d .shift ctx) extra := by
  rw [Read.incremental_step (body := relational) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos relational = _
  rw [relational_eq, Doc.eval_foldLeft, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  simp only [Doc.eval_many, eval_relationalStep (src := src), relationalReply, operatorReply, operatorRest, foldBuilders]

end Spec.TypeScript.Full
