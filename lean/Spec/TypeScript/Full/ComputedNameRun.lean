import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

inductive BracketForm where
  | computed
  | element

def BracketForm.rule : BracketForm → Rule
  | .computed => .computed_name
  | .element => .element_access

def BracketForm.build (form : BracketForm) (ctx : Context) (span : Span) (value : Node) : Node :=
  match form with
  | .computed => Node.inContext ctx span .computedPropertyName (.child value .nil)
  | .element => value

def BracketForm.offset (form : BracketForm) (next : Nat) (right : Token) : Nat :=
  match form with
  | .computed => next
  | .element => right.span.start

def bracketFinish (form : BracketForm) (src : Source) (ctx : Context) (pos : Nat) (left : Token)
    (child : Reply Node) : Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit value next first =>
    match scan src next .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok right =>
      if right.kind = .rightBracket then
        .hit (form.build ctx ⟨left.span.start, right.span.stop⟩ value) right.span.stop
          ⟨left :: (first.tokens ++ [right]),
            ⟨form.rule, "brackets", pos, right.span.stop⟩ :: first.marks⟩
      else .fail (.syntaxError (form.offset next right))

def bracketReply (form : BracketForm) (src : Source) (ctx : Context) (pos : Nat)
    (expression : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBracket then
      bracketFinish form src ctx pos left (expression left.span.stop)
    else .fail .miss

abbrev computedNameFinish := bracketFinish .computed
abbrev computedNameReply := bracketReply .computed
abbrev elementAccessFinish := bracketFinish .element
abbrev elementAccessReply := bracketReply .element

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem bracketFinish_committed {form : BracketForm} {left : Token} {child : Reply Node} :
    bracketFinish form src ctx pos left child ≠ .fail .miss := by
  unfold bracketFinish cutReply
  cases child with
  | fail why => cases why <;> simp
  | hit v q first =>
    dsimp only
    split
    · simp
    split <;> simp

theorem computedNameFinish_committed {left : Token} {child : Reply Node} :
    computedNameFinish src ctx pos left child ≠ .fail .miss :=
  bracketFinish_committed

theorem eval_computedName :
    eval src call ctx pos computedName =
      computedNameReply src ctx pos (call .expression (ctx.enter .allowIn)) := by
  rw [computedName, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, Form.delimited,
    eval, eval, tok, eval, computedNameReply, bracketReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_within, eval_ref, bracketFinish]
      cases cutReply left.span.stop (call .expression (ctx.enter .allowIn) left.span.stop) with
      | fail => rfl
      | hit value next first =>
        simp only [tok, eval]
        cases scan src next .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases hr : right.kind = .rightBracket <;>
            simp [hr, markReply, Enclosed.span, Derivation.append,
              BracketForm.rule, BracketForm.build, BracketForm.offset]
    · simp [hk, markReply]

theorem eval_requiredRight {r : Rule} {kind : TokenKind} (notEof : kind ≠ .eof) :
    eval src call ctx pos (requiredRight (r := r) kind) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = kind then .hit t t.span.stop {tokens := [t]}
        else .fail (.syntaxError t.span.start) := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [requiredRight, eval, hs]
  | ok t =>
    by_cases hk : t.kind = kind
    · simp [requiredRight, eval, hs, hk, tok, notEof, Derivation.append]
    · simp [requiredRight, eval, hs, hk]

theorem eval_elementAccess :
    eval src call ctx pos elementAccess =
      elementAccessReply src ctx pos (call .expression (ctx.enter .allowIn)) := by
  rw [elementAccess, eval_tag, ite_eq_left (by rfl), eval, Form.delimited,
    eval, eval, tok, eval, elementAccessReply, bracketReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_within, eval_ref, bracketFinish]
      cases cutReply left.span.stop (call .expression (ctx.enter .allowIn) left.span.stop) with
      | fail => rfl
      | hit value next first =>
        simp only [eval_cut, eval_requiredRight (kind := .rightBracket) (by decide)]
        cases scan src next .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases hr : right.kind = .rightBracket <;>
            simp [hr, markReply, cutReply, Derivation.append,
              BracketForm.rule, BracketForm.build, BracketForm.offset]
    · simp [hk, markReply]

theorem run_incremental_computed_name (d : Nat) (he : extra .computed_name = true) :
    run (incremental extra) src (d + 1) .computed_name ctx pos =
      computedNameReply src ctx pos
        (run (incremental extra) src d .expression (ctx.enter .allowIn)) := by
  rw [run, incremental_step (body := computedName) he rfl]
  exact eval_computedName (call := run (incremental extra) src d)

theorem run_incremental_element_access (d : Nat) (he : extra .element_access = true) :
    run (incremental extra) src (d + 1) .element_access ctx pos =
      elementAccessReply src ctx pos
        (run (incremental extra) src d .expression (ctx.enter .allowIn)) := by
  rw [run, incremental_step (body := elementAccess) he rfl]
  exact eval_elementAccess (call := run (incremental extra) src d)

end Spec.TypeScript.Full
