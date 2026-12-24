import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def conditionalRight (ctx : Context) (test : Node) (pos : Nat) (question : Token)
    (yes : Node) (first : Derivation) (colon : Token) (right : Reply Node) : Reply Node :=
  match cutReply colon.span.stop right with
  | .fail why => .fail why
  | .hit no stop rest =>
    .hit (Node.conditional ctx test question.span yes colon.span no) stop
      ⟨question :: (first.tokens ++ colon :: rest.tokens),
        ⟨.conditional_expression, "ternary", pos, stop⟩ :: (first.marks ++ rest.marks)⟩

def conditionalColon (src : Read.Input) (ctx : Context) (test : Node) (pos : Nat) (question : Token)
    (yes : Node) (next : Nat) (first : Derivation) (right : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
  | .error e => .fail (.lexical e)
  | .ok colon =>
    if colon.kind = .colon then
      conditionalRight ctx test pos question yes first colon (right colon.span.stop)
    else .fail (.syntaxError next)

def conditionalMiddle (src : Read.Input) (ctx : Context) (test : Node) (pos : Nat) (question : Token)
    (middle : Reply Node) (right : Nat → Reply Node) : Reply Node :=
  match cutReply question.span.stop middle with
  | .fail why => .fail why
  | .hit yes next first => conditionalColon src ctx test pos question yes next first right

def conditionalRest (src : Read.Input) (ctx : Context) (test : Node) (pos : Nat)
    (middle right : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok question =>
    if question.kind = .question then
      conditionalMiddle src ctx test pos question (middle question.span.stop) right
    else .hit test pos {}

def conditionalReply (src : Read.Input) (ctx : Context) (pos : Nat) (head : Reply Node)
    (middle right : Nat → Reply Node) : Reply Node :=
  bindReply (markReply .conditional_expression "binary" pos head)
    (fun test q => conditionalRest src ctx test q middle right)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos q : Nat} {extra : Rule → Bool}

theorem conditionalReply_hit {head : Reply Node} {test : Node} {tr : Derivation}
    {middle right : Nat → Reply Node} (hit : head = .hit test q tr) :
    conditionalReply src ctx pos head middle right =
      prependReply { tr with marks := ⟨.conditional_expression, "binary", pos, q⟩ :: tr.marks }
        (conditionalRest src ctx test q middle right) := by
  simp only [conditionalReply, hit, markReply, bindReply]
  cases conditionalRest src ctx test q middle right <;> rfl

theorem eval_conditionalReply :
    Doc.eval src.entry src.bytes call ctx pos conditionalExpression =
      conditionalReply src ctx pos (call .logical_or ctx pos)
        (call .assignment_expression (ctx.enter .conditionalTrue)) (call .assignment_expression ctx) := by
  rw [conditionalExpression, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_ref, conditionalReply]
  cases call .logical_or ctx pos with
  | fail => rfl
  | hit test start tr =>
    dsimp only [markReply, bindReply, conditionalRest]
    rw [Doc.eval_opt, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, tok, Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes start .normal with
    | error => rfl
    | ok question =>
      by_cases hq : question.kind = .question
      case neg => simp [hq, markReply, optReply, Derivation.append]
      have ne : question.kind ≠ .eof := by rw [hq]; decide
      simp only [ite_eq_left (And.intro hq ne), ite_eq_left hq, conditionalMiddle]
      rw [Doc.eval, Doc.eval_cut, Doc.eval_within, Doc.eval_ref]
      cases call .assignment_expression (ctx.enter .conditionalTrue) question.span.stop with
      | fail why => cases why <;> rfl
      | hit yes next first =>
        dsimp only [cutReply, conditionalColon]
        rw [Doc.eval, Doc.eval_cut, tok, Doc.eval]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
        | error => rfl
        | ok colon =>
          by_cases hc : colon.kind = .colon
          case neg => simp [hc, cutReply, markReply, optReply]
          have he : colon.kind ≠ .eof := by rw [hc]; decide
          simp only [ite_eq_left (And.intro hc he), ite_eq_left hc, Doc.eval_cut, Doc.eval_ref,
            cutReply, conditionalRight]
          cases call .assignment_expression ctx colon.span.stop with
          | fail why => cases why <;> rfl
          | hit => rfl

theorem run_incremental_conditional_expression (d : Nat) (on : extra .conditional_expression = true) :
    Read.run (incremental extra) src (d + 1) .conditional_expression ctx pos =
      conditionalReply src ctx pos (Read.run (incremental extra) src d .logical_or ctx pos)
        (Read.run (incremental extra) src d .assignment_expression (ctx.enter .conditionalTrue))
        (Read.run (incremental extra) src d .assignment_expression ctx) := by
  rw [Read.incremental_step (body := conditionalExpression) on rfl (by decide), Read.eval]
  exact eval_conditionalReply (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
