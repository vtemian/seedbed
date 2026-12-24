import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.UnaryRest

namespace Spec.TypeScript.Full

open Initial

def unaryDispatch (ctx : Context) (pos : Nat) (t : Token) (child rest : Reply Node) : Reply Node :=
  if t.kind = .plus then
    prefixResult ctx .unary_expression "plus" .plus (by decide) pos t child
  else if t.kind = .minus then
    prefixResult ctx .unary_expression "minus" .minus (by decide) pos t child
  else if t.kind = .tilde then
    prefixResult ctx .unary_expression "tilde" .tilde (by decide) pos t child
  else if t.kind = .bang then
    prefixResult ctx .unary_expression "not" .bang (by decide) pos t child
  else if t.kind = .kwDelete then
    keywordResult ctx .unary_expression "delete" .deleteExpression (fun n => .child n .nil) pos t child
  else if t.kind = .kwTypeof then
    keywordResult ctx .unary_expression "typeof" .typeOfExpression (fun n => .child n .nil) pos t child
  else if t.kind = .kwVoid then
    keywordResult ctx .unary_expression "void" .voidExpression (fun n => .child n .nil) pos t child
  else rest

def unaryReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    unaryDispatch ctx pos t (call .unary_expression (ctx.enter (.jsx .unary)) t.span.stop)
      (unaryRest ctx pos t call)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem eval_keywordUnary (label : Alternative .unary_expression) (op : TokenKind)
    (kind : Kind) (fields : Node → Fields Node kind.layout)
    (active : enabled .unary_expression label ctx = true) (ne : op ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (keywordUnary label op kind fields) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = op then
          keywordResult ctx .unary_expression label.val kind fields pos t
            (call .unary_expression (ctx.enter (.jsx .unary)) t.span.stop)
        else .fail .miss := by
  rw [keywordUnary, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = op
    · have he : t.kind ≠ .eof := fun eq => ne (hk.symm.trans eq)
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, Doc.eval_cut, keywordResult,
        unaryOperand, Doc.eval_within, Doc.eval_ref]
      cases cutReply t.span.stop
        (call .unary_expression (ctx.enter (.jsx .unary)) t.span.stop) <;> rfl
    · simp [hk, markReply]

private theorem choiceReply_miss (x : Reply Node) : choiceReply (.fail .miss) x = x := rfl

theorem eval_unaryReply (active : extra .type_assertion = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos unaryExpression =
      unaryReply src ctx pos (Read.run (incremental extra) src d) := by
  delta unaryExpression unaryPrefixes
  simp only [List.foldr]
  rw [Doc.eval_choice, eval_prefixUnary (src := src) (r := .unary_expression) ⟨"plus", by decide⟩ .plus
    (by decide) unaryOperand (by rfl)]
  rw [Doc.eval_choice, eval_prefixUnary (src := src) (r := .unary_expression) ⟨"minus", by decide⟩ .minus
    (by decide) unaryOperand (by rfl)]
  rw [Doc.eval_choice, eval_prefixUnary (src := src) (r := .unary_expression) ⟨"tilde", by decide⟩ .tilde
    (by decide) unaryOperand (by rfl)]
  rw [Doc.eval_choice, eval_prefixUnary (src := src) (r := .unary_expression) ⟨"not", by decide⟩ .bang
    (by decide) unaryOperand (by rfl)]
  rw [Doc.eval_choice, eval_keywordUnary (src := src) ⟨"delete", by decide⟩ .kwDelete .deleteExpression
    (fun n => .child n .nil) (by rfl) (by decide)]
  rw [Doc.eval_choice, eval_keywordUnary (src := src) ⟨"typeof", by decide⟩ .kwTypeof .typeOfExpression
    (fun n => .child n .nil) (by rfl) (by decide)]
  rw [Doc.eval_choice, eval_keywordUnary (src := src) ⟨"void", by decide⟩ .kwVoid .voidExpression
    (fun n => .child n .nil) (by rfl) (by decide)]
  rw [unaryReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    rw [eval_unaryRest (src := src) hs active]
    simp only [unaryOperand, Doc.eval_within, Doc.eval_ref, unaryDispatch]
    by_cases hk : t.kind = .plus
    · simp only [ite_eq_left hk]
      exact prefixResult_choice _ _
    simp only [ite_eq_right hk, choiceReply_miss]
    by_cases hk : t.kind = .minus
    · simp only [ite_eq_left hk]
      exact prefixResult_choice _ _
    simp only [ite_eq_right hk, choiceReply_miss]
    by_cases hk : t.kind = .tilde
    · simp only [ite_eq_left hk]
      exact prefixResult_choice _ _
    simp only [ite_eq_right hk, choiceReply_miss]
    by_cases hk : t.kind = .bang
    · simp only [ite_eq_left hk]
      exact prefixResult_choice _ _
    simp only [ite_eq_right hk, choiceReply_miss]
    by_cases hk : t.kind = .kwDelete
    · simp only [ite_eq_left hk]
      exact keywordResult_choice _ _
    simp only [ite_eq_right hk, choiceReply_miss]
    by_cases hk : t.kind = .kwTypeof
    · simp only [ite_eq_left hk]
      exact keywordResult_choice _ _
    simp only [ite_eq_right hk, choiceReply_miss]
    by_cases hk : t.kind = .kwVoid
    · simp only [ite_eq_left hk]
      exact keywordResult_choice _ _
    simp only [ite_eq_right hk, choiceReply_miss]

theorem run_incremental_unary_expression (d : Nat) (on : extra .unary_expression = true)
    (active : extra .type_assertion = true) :
    Read.run (incremental extra) src (d + 1) .unary_expression ctx pos =
      unaryReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := unaryExpression) on rfl (by decide), Read.eval]
  exact eval_unaryReply (src := src) (d := d) active

end Spec.TypeScript.Full
