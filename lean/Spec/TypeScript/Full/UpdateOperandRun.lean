import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.PrefixUnaryRun

namespace Spec.TypeScript.Full

open Initial

def UpdateOp.postNode (op : UpdateOp) (ctx : Context) (t : Token) (operand : Node) : Node :=
  Node.inContext ctx ⟨operand.span.start, t.span.stop⟩ .postfixUnaryExpression
    (.token op.kind op.postfixKind (.child operand .nil))

def updateFinish (src : Read.Input) (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  match markReply .update_expression "operand" pos child with
  | .fail why => .fail why
  | .hit operand q first =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.precedingLineBreak then .hit operand q first
      else match updateOp t.kind with
        | none => .hit operand q first
        | some op =>
          .hit (op.postNode ctx t operand) t.span.stop
            (first.append ⟨[t], [⟨.update_expression, op.postLabel, q, t.span.stop⟩]⟩)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

private theorem eval_postfix (label : Alternative .update_expression) (kind : TokenKind)
    (h : kind ∈ [TokenKind.increment, .decrement]) (active : enabled .update_expression label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (postfixUpdate label kind h) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.precedingLineBreak then .fail .miss
        else if t.kind = kind then
          .hit (fun operand => Node.inContext ctx ⟨operand.span.start, t.span.stop⟩
            .postfixUnaryExpression (.token kind h (.child operand .nil))) t.span.stop
            ⟨[t], [⟨.update_expression, label.val, pos, t.span.stop⟩]⟩
        else .fail .miss := by
  have ne : kind ≠ .eof := by
    intro eq
    subst kind
    simp at h
  rw [postfixUpdate, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, postfixToken, Doc.eval, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = kind
    · have he : t.kind ≠ .eof := fun eq => ne (hk.symm.trans eq)
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      cases t.precedingLineBreak <;> rfl
    · simp [hk, markReply]

theorem eval_updateTail :
    Doc.eval src.entry src.bytes call ctx pos updateTail =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.precedingLineBreak then .fail .miss
        else match updateOp t.kind with
          | none => .fail .miss
          | some op =>
            .hit (op.postNode ctx t) t.span.stop
              ⟨[t], [⟨.update_expression, op.postLabel, pos, t.span.stop⟩]⟩ := by
  rw [updateTail, Doc.eval_choice,
    eval_postfix (src := src) ⟨"post_increment", by decide⟩ .increment (by decide) (by rfl),
    eval_postfix (src := src) ⟨"post_decrement", by decide⟩ .decrement (by decide) (by rfl)]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    cases t.precedingLineBreak with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, updateOp]
      by_cases inc : t.kind = .increment
      · simp only [ite_eq_left inc]
        rfl
      · simp only [ite_eq_right inc]
        by_cases dec : t.kind = .decrement
        · simp only [ite_eq_left dec]
          rfl
        · simp only [ite_eq_right dec]
          rfl

theorem eval_updateOperand :
    Doc.eval src.entry src.bytes call ctx pos updateOperand = updateFinish src ctx pos (call .left_hand_side ctx pos) := by
  rw [updateOperand, Doc.eval, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, updateFinish]
  cases call .left_hand_side ctx pos with
  | fail => rfl
  | hit operand q tr =>
    simp only [markReply, Doc.eval_opt, eval_updateTail (src := src)]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => rfl
    | ok t =>
      dsimp only
      cases t.precedingLineBreak with
      | true => simp [optReply, Derivation.append]
      | false =>
        cases updateOp t.kind with
        | none => simp [optReply, Derivation.append]
        | some op => rfl

end Spec.TypeScript.Full
