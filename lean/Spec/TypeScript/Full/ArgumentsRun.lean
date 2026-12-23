import Spec.TypeScript.Full.CommaCollect
import Spec.TypeScript.Full.ComputedNameRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

inductive ParenForm where
  | arguments
  | parameters

def ParenForm.rule : ParenForm → Rule
  | .arguments => .arguments
  | .parameters => .parameter_list

def ParenForm.label : ParenForm → String
  | .arguments => "parentheses"
  | .parameters => "parameters"

def ParenForm.right {r : Rule} : ParenForm → Body r Token
  | .arguments => tok .rightParen
  | .parameters => requiredRight .rightParen

def ParenForm.offset (form : ParenForm) (stop : Nat) (right : Token) : Nat :=
  match form with
  | .arguments => stop
  | .parameters => right.span.start

def parenFinish (form : ParenForm) (src : Source) (ctx : Context) (start : Nat)
    (items : Items Node) : Reply Delimited :=
  match scan src items.span.stop .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .rightParen then
      .hit ⟨⟨start, right.span.stop⟩, items⟩ right.span.stop {tokens := [right]}
    else .fail (.syntaxError (form.offset items.span.stop right))

def parenReply (form : ParenForm) (src : Source) (ctx : Context) (pos : Nat)
    (element : Nat → Reply Node) : Reply Delimited :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then
      markReply form.rule form.label pos
        (prependReply {tokens := [left]}
          (commaCollect src ctx (emptyArrayItems left.span.stop) element
            (parenFinish form src ctx left.span.start)))
    else .fail .miss

abbrev argumentsFinish := parenFinish .arguments
abbrev argumentsReply := parenReply .arguments

theorem parenFinish_committed {form : ParenForm} {src : Source} {ctx : Context}
    {start : Nat} {items : Items Node} :
    parenFinish form src ctx start items ≠ .fail .miss := by
  unfold parenFinish
  split
  · simp
  split <;> simp

theorem parenFinish_settled {form : ParenForm} {src : Source} {ctx : Context}
    {start : Nat} {items : Items Node} (r : Rule) :
    parenFinish form src ctx start items ≠ .fail (.pending r) := by
  unfold parenFinish
  split
  · simp
  split <;> simp

theorem eval_parenClose {r : Rule} (form : ParenForm) :
    eval (owner := r) src call ctx pos (.cut form.right) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok right =>
        if right.kind = .rightParen then .hit right right.span.stop {tokens := [right]}
        else .fail (.syntaxError (form.offset pos right)) := by
  rw [eval_cut]
  cases form with
  | arguments =>
    rw [ParenForm.right, tok, eval]
    cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok t => by_cases hk : t.kind = .rightParen <;> simp [hk, cutReply, ParenForm.offset]
  | parameters =>
    rw [ParenForm.right, eval_requiredRight (kind := .rightParen) (by decide)]
    cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok t => by_cases hk : t.kind = .rightParen <;> simp [hk, cutReply, ParenForm.offset]

theorem eval_paren (form : ParenForm) (item : Body form.rule Node) :
    markReply form.rule form.label pos (eval (owner := form.rule) src call ctx pos
      (.map (fun (e : Enclosed (Items Node)) => (⟨e.span, e.value⟩ : Delimited))
        (.delimited (tok .leftParen) (.commaItems item true true) form.right))) =
      parenReply form src ctx pos (fun p => eval src call ctx p item) := by
  rw [eval, Form.delimited, eval, eval, tok, eval, parenReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_commaItemsTail _ rfl]
      simp only [commaCollect]
      cases hi : commaItemsTail src ctx (emptyArrayItems left.span.stop)
          (fun p => eval src call ctx p item) with
      | fail why =>
        cases why
        case miss => exact False.elim (commaItemsTail_committed hi)
        all_goals rfl
      | hit done next body =>
        simp only [cutReply, eval_parenClose, bindReply, parenFinish, commaItemsTail_span hi]
        cases scan src next .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases ht : right.kind = .rightParen <;> simp only [ht, ↓reduceIte] <;> rfl
    · simp [hk, markReply]

theorem eval_arguments :
    eval src call ctx pos arguments =
      argumentsReply src ctx pos (call .argument ctx) := by
  rw [arguments, eval_tag, ite_eq_left (by rfl)]
  have eq := eval_paren (src := src) (call := call) (ctx := ctx) (pos := pos)
    .arguments (.ref .argument)
  simp only [eval_ref] at eq
  exact eq

theorem run_incremental_arguments (d : Nat)
    (he : extra .arguments = true) :
    run (incremental extra) src (d + 1) .arguments ctx pos =
      argumentsReply src ctx pos
        (run (incremental extra) src d .argument ctx) := by
  rw [run, incremental_step (body := arguments) he rfl]
  exact eval_arguments (call := run (incremental extra) src d)

end Spec.TypeScript.Full
