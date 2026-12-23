import Spec.TypeScript.Full.ArrayElementRun

namespace Spec.TypeScript.Full

open Initial

def arrayLiteralClose (src : Source) (ctx : Context) (start : Nat) (lineBreak : Bool)
    (items : Items Node) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .rightBracket then
      .hit (Node.inContext ctx ⟨start, right.span.stop⟩ .arrayLiteralExpression
        (.many items (.flag lineBreak .nil))) right.span.stop {tokens := [right]}
    else .fail (.syntaxError pos)

def arrayLiteralFinish (src : Source) (ctx : Context) (start : Nat) (lineBreak : Bool)
    (answer : Reply (Items Node)) : Reply Node :=
  bindReply answer (arrayLiteralClose src ctx start lineBreak)

def arrayLiteralReply (src : Source) (ctx : Context) (pos : Nat)
    (elements : Nat → Reply (Items Node)) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBracket then
      match scan src left.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok peek =>
        markReply .array_literal "brackets" pos (prependReply {tokens := [left]}
          (arrayLiteralFinish src ctx left.span.start peek.precedingLineBreak
            (cutReply left.span.stop (elements left.span.stop))))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool} {lineBreak : Bool} {items : Items Node} {answer : Reply (Items Node)}

theorem arrayLiteralClose_committed :
    arrayLiteralClose src ctx start lineBreak items pos ≠ .fail .miss := by
  unfold arrayLiteralClose
  split
  · simp
  split <;> simp

theorem arrayLiteralClose_settled (owner : Rule) :
    arrayLiteralClose src ctx start lineBreak items pos ≠ .fail (.pending owner) := by
  unfold arrayLiteralClose
  split
  · simp
  split <;> simp

theorem arrayLiteralFinish_committed :
    arrayLiteralFinish src ctx start lineBreak (cutReply pos answer) ≠ .fail .miss := by
  cases answer with
  | fail why => cases why <;> simp [arrayLiteralFinish, cutReply, bindReply]
  | hit v q first =>
    simp only [arrayLiteralFinish, cutReply, bindReply]
    cases h : arrayLiteralClose src ctx start lineBreak v q with
    | hit => simp
    | fail why =>
      cases why <;> simp
      exact arrayLiteralClose_committed h

theorem arrayLiteralFinish_hit {q : Nat} {first : Derivation} :
    arrayLiteralFinish src ctx start lineBreak (.hit items q first) =
      prependReply first (arrayLiteralClose src ctx start lineBreak items q) := by
  simp only [arrayLiteralFinish, bindReply]
  cases arrayLiteralClose src ctx start lineBreak items q <;> rfl

theorem eval_arrayLiteral :
    eval src call ctx pos arrayLiteral = arrayLiteralReply src ctx pos (call .array_elements ctx) := by
  rw [arrayLiteral, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, Form.delimited,
    eval, eval, tok, eval, arrayLiteralReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval, eval]
      cases scan src left.span.stop .normal ctx.mode with
      | error => rfl
      | ok peek =>
        simp only [eval_ref]
        cases call .array_elements ctx left.span.stop with
        | fail why => cases why <;> rfl
        | hit v q first =>
          simp only [cutReply, arrayLiteralFinish, bindReply, arrayLiteralClose, tok, eval]
          cases scan src q .normal ctx.mode with
          | error => rfl
          | ok right =>
            by_cases hr : right.kind = .rightBracket <;>
              simp [hr, markReply, prependReply, Enclosed.span, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_array_literal (d : Nat) (on : extra .array_literal = true) :
    run (incremental extra) src (d + 1) .array_literal ctx pos =
      arrayLiteralReply src ctx pos (run (incremental extra) src d .array_elements ctx) := by
  rw [run, incremental_step (body := arrayLiteral) on rfl]
  exact eval_arrayLiteral (call := run (incremental extra) src d)

end Spec.TypeScript.Full
