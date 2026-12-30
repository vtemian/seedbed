import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ConditionalTypeRead
import Spec.TypeScript.Full.TypeGroupEval

namespace Spec.TypeScript.Full

open Initial

def Node.conditionalType (ctx : Context) (check bound yes no : Node) : Node :=
  Node.inContext ctx ⟨check.span.start, no.span.stop⟩ .conditionalType
    (.child check (.child bound (.child yes (.child no .nil))))

def conditionalChild (src : Read.Input) (ctx : Context) (call : Call Value) (scope : Scope)
    (pos : Nat) : Reply Node :=
  typeOperandReply src ctx pos (call .type (ctx.enter scope) pos)

def conditionalFalseType (src : Read.Input) (ctx : Context) (call : Call Value)
    (check bound yes : Node) (pos : Nat) : Reply Node :=
  bindReply (conditionalSeparatorReply src ctx pos .colon) fun _ p =>
    bindReply (conditionalChild src ctx call .conditionalArm p) fun no stop =>
      .hit (Node.conditionalType ctx check bound yes no) stop {}

def conditionalTrueType (src : Read.Input) (ctx : Context) (call : Call Value)
    (check bound : Node) (pos : Nat) : Reply Node :=
  bindReply (conditionalSeparatorReply src ctx pos .question) fun _ p =>
    bindReply (conditionalChild src ctx call .conditionalArm p)
      (conditionalFalseType src ctx call check bound)

def conditionalTypeBody (src : Read.Input) (ctx : Context) (call : Call Value) (check : Node)
    (pos : Nat) : Reply Node :=
  bindReply (conditionalChild src ctx call .conditionalBound pos)
    (conditionalTrueType src ctx call check)

def conditionalTypeRest (src : Read.Input) (ctx : Context) (call : Call Value) (check : Node)
    (pos : Nat) : Reply Node :=
  match conditionalExtendsReply src ctx pos with
  | .fail .miss => .hit check pos {}
  | .fail why => .fail why
  | .hit _ p trace => markReply .conditional_type "extends" pos
      (prependReply trace (cutReply p (conditionalTypeBody src ctx call check p)))

def conditionalTypeReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  bindReply (markReply .conditional_type "union" pos (call .union_type ctx pos))
    (conditionalTypeRest src ctx call)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private abbrev conditionalParts : Body .conditional_type (Node × Unit × Node × Unit × Node) :=
  .seq (conditionalOperand .conditionalBound)
    (.seq (conditionalSeparator .question)
      (.seq (conditionalOperand .conditionalArm)
        (.seq (conditionalSeparator .colon) (conditionalOperand .conditionalArm))))

private theorem conditionalParts_reply (check : Node) :
    bindReply (Doc.eval src.entry src.bytes call ctx pos conditionalParts) (fun (b, _, y, _, n) stop =>
      .hit (Node.conditionalType ctx check b y n) stop {}) =
      conditionalTypeBody src ctx call check pos := by
  simp only [conditionalParts, Doc.eval_seq, eval_conditionalOperand_reply (src := src),
    eval_conditionalSeparator (src := src) (k := .question) (by decide),
    eval_conditionalSeparator (src := src) (k := .colon) (by decide),
    bindReply_assoc, bindReply_pure, conditionalTypeBody, conditionalChild]
  rfl

theorem eval_conditionalType :
    Doc.eval src.entry src.bytes call ctx pos conditionalType = conditionalTypeReply src ctx pos call := by
  rw [conditionalType, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    conditionalTypeReply]
  cases call .union_type ctx pos with
  | fail => rfl
  | hit check q first =>
    dsimp only [markReply, bindReply]
    rw [Doc.eval_opt, conditionalTail, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval,
      eval_conditionalExtends (src := src), conditionalTypeRest]
    cases conditionalExtendsReply src ctx q with
    | fail why => cases why <;> simp [markReply, optReply, Derivation.append]
    | hit kw start trace =>
      dsimp only
      rw [Doc.eval_cut, ← conditionalParts_reply]
      cases Doc.eval src.entry src.bytes call ctx start conditionalParts with
      | fail why => cases why <;> rfl
      | hit => simp [markReply, optReply, cutReply, prependReply, bindReply,
          Node.conditionalType, Derivation.append]

theorem conditionalTypeReply_hit {check : Node} {stop : Nat} {tr : Derivation}
    (hit : call .union_type ctx pos = .hit check stop tr) :
    conditionalTypeReply src ctx pos call =
      prependReply {tr with marks := ⟨.conditional_type, "union", pos, stop⟩ :: tr.marks}
        (conditionalTypeRest src ctx call check stop) := by
  simp only [conditionalTypeReply, hit, markReply, bindReply]
  cases conditionalTypeRest src ctx call check stop <;> rfl

theorem run_incremental_conditional_type (d : Nat) (on : extra .conditional_type = true) :
    Read.run (incremental extra) src (d + 1) .conditional_type ctx pos =
      conditionalTypeReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := conditionalType) on rfl (by decide), Read.eval]
  exact eval_conditionalType (src := src) (call := Read.run (incremental extra) src d)

theorem run_incremental_type (d : Nat) (on : extra .type = true) :
    Read.run (incremental extra) src (d + 1) .type ctx pos =
      if src.language.typed then
        choiceReply (markReply .type "function" pos
          (Read.run (incremental extra) src d .function_type (ctx.enter .type) pos))
        (choiceReply (markReply .type "constructor" pos
          (Read.run (incremental extra) src d .constructor_type (ctx.enter .type) pos))
        (markReply .type "conditional" pos
          (Read.run (incremental extra) src d .conditional_type (ctx.enter .type) pos)))
      else .fail .miss := by
  rw [Read.incremental_typed (body := typeRule) on rfl rfl, Read.eval]
  split
  case isFalse => rfl
  exact typeRule_result (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
