import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def bracketFinish (form : BracketForm) (src : Read.Input) (ctx : Context) (pos : Nat) (left : Token)
    (child : Reply Node) : Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit value next first =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
    | .error e => .fail (.lexical e)
    | .ok right =>
      if right.kind = .rightBracket then
        .hit (form.build ctx ⟨left.span.start, right.span.stop⟩ value) right.span.stop
          ⟨left :: (first.tokens ++ [right]),
            ⟨form.rule, "brackets", pos, right.span.stop⟩ :: first.marks⟩
      else .fail (.syntaxError (form.offset next right))

def bracketReply (form : BracketForm) (src : Read.Input) (ctx : Context) (pos : Nat)
    (expression : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBracket then
      bracketFinish form src ctx pos left (expression left.span.stop)
    else .fail .miss

abbrev computedNameFinish := bracketFinish .computed
abbrev computedNameReply := bracketReply .computed
abbrev elementAccessFinish := bracketFinish .element
abbrev elementAccessReply := bracketReply .element

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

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
    Doc.eval src.entry src.bytes call ctx pos computedName =
      computedNameReply src ctx pos (call .expression (ctx.enter .allowIn)) := by
  rw [computedName, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Form.delimited,
    Doc.eval, Doc.eval, tok, Doc.eval, computedNameReply, bracketReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, Doc.eval_within, Doc.eval_ref, bracketFinish]
      cases cutReply left.span.stop (call .expression (ctx.enter .allowIn) left.span.stop) with
      | fail => rfl
      | hit value next first =>
        simp only [tok, Doc.eval]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
        | error => rfl
        | ok right =>
          by_cases hr : right.kind = .rightBracket <;>
            simp [hr, markReply, Enclosed.span, Derivation.append,
              BracketForm.rule, BracketForm.build, BracketForm.offset]
    · simp [hk, markReply]

theorem eval_requiredRight {r : Rule} {kind : TokenKind} (notEof : kind ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (requiredRight (r := r) kind) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = kind then .hit t t.span.stop {tokens := [t]}
        else .fail (.syntaxError t.span.start) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [requiredRight, Doc.eval, hs]
  | ok t =>
    by_cases hk : t.kind = kind
    · simp [requiredRight, Doc.eval, hs, hk, tok, notEof, Derivation.append]
    · simp [requiredRight, Doc.eval, hs, hk]

theorem eval_elementAccess :
    Doc.eval src.entry src.bytes call ctx pos elementAccess =
      elementAccessReply src ctx pos (call .expression (ctx.enter .allowIn)) := by
  rw [elementAccess, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Form.delimited,
    Doc.eval, Doc.eval, tok, Doc.eval, elementAccessReply, bracketReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, Doc.eval_within, Doc.eval_ref, bracketFinish]
      cases cutReply left.span.stop (call .expression (ctx.enter .allowIn) left.span.stop) with
      | fail => rfl
      | hit value next first =>
        simp only [Doc.eval_cut, eval_requiredRight (src := src) (kind := .rightBracket) (by decide)]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
        | error => rfl
        | ok right =>
          by_cases hr : right.kind = .rightBracket <;>
            simp [hr, markReply, cutReply, Derivation.append,
              BracketForm.rule, BracketForm.build, BracketForm.offset]
    · simp [hk, markReply]

theorem run_incremental_computed_name (d : Nat) (he : extra .computed_name = true) :
    Read.run (incremental extra) src (d + 1) .computed_name ctx pos =
      computedNameReply src ctx pos
        (Read.run (incremental extra) src d .expression (ctx.enter .allowIn)) := by
  rw [Read.incremental_step (body := computedName) he rfl (by decide), Read.eval]
  exact eval_computedName (src := src) (call := Read.run (incremental extra) src d)

theorem run_incremental_element_access (d : Nat) (he : extra .element_access = true) :
    Read.run (incremental extra) src (d + 1) .element_access ctx pos =
      elementAccessReply src ctx pos
        (Read.run (incremental extra) src d .expression (ctx.enter .allowIn)) := by
  rw [Read.incremental_step (body := elementAccess) he rfl (by decide), Read.eval]
  exact eval_elementAccess (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
