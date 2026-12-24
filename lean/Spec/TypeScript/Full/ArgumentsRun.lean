import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CommaCollect
import Spec.TypeScript.Full.ComputedNameRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

inductive CommaForm where
  | arguments
  | parameters
  | typeParameters

def CommaForm.rule : CommaForm → Rule
  | .arguments => .arguments
  | .parameters => .parameter_list
  | .typeParameters => .type_parameters

def CommaForm.label : CommaForm → String
  | .arguments => "parentheses"
  | .parameters => "parameters"
  | .typeParameters => "list"

def CommaForm.opening : CommaForm → TokenKind
  | .arguments | .parameters => .leftParen
  | .typeParameters => .less

def CommaForm.closeGoal : CommaForm → Goal
  | .arguments | .parameters => .normal
  | .typeParameters => .typeDelimiter

def CommaForm.closing : CommaForm → TokenKind
  | .arguments | .parameters => .rightParen
  | .typeParameters => .greater

def CommaForm.right {r : Rule} : CommaForm → Body r Token
  | .arguments => tok .rightParen
  | .parameters => requiredRight .rightParen
  | .typeParameters => typeArgumentClose

def CommaForm.offset (form : CommaForm) (stop : Nat) (right : Token) : Nat :=
  match form with
  | .arguments => stop
  | .parameters | .typeParameters => right.span.start

def enclosedFinish (form : CommaForm) (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop form.closeGoal with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = form.closing then
      .hit ⟨⟨start, right.span.stop⟩, items⟩ right.span.stop {tokens := [right]}
    else .fail (.syntaxError (form.offset items.span.stop right))

def enclosedReply (form : CommaForm) (src : Read.Input) (ctx : Context) (pos : Nat)
    (element : Nat → Reply Node) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = form.opening then
      markReply form.rule form.label pos
        (prependReply {tokens := [left]}
          (commaCollect src ctx (emptyArrayItems left.span.stop) element
            (enclosedFinish form src ctx left.span.start)))
    else .fail .miss

abbrev argumentsFinish := enclosedFinish .arguments
abbrev argumentsReply := enclosedReply .arguments

theorem enclosedFinish_committed {form : CommaForm} {src : Read.Input} {ctx : Context}
    {start : Nat} {items : Items Node} :
    enclosedFinish form src ctx start items ≠ .fail .miss := by
  unfold enclosedFinish
  split
  · simp
  split <;> simp

theorem enclosedFinish_settled {form : CommaForm} {src : Read.Input} {ctx : Context}
    {start : Nat} {items : Items Node} (r : Rule) :
    enclosedFinish form src ctx start items ≠ .fail (.pending r) := by
  unfold enclosedFinish
  split
  · simp
  split <;> simp

theorem eval_enclosedClose {r : Rule} (form : CommaForm) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (.cut form.right) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos form.closeGoal with
      | .error e => .fail (.lexical e)
      | .ok right =>
        if right.kind = form.closing then .hit right right.span.stop {tokens := [right]}
        else .fail (.syntaxError (form.offset pos right)) := by
  rw [Doc.eval_cut]
  cases form with
  | arguments =>
    rw [CommaForm.right, tok, Doc.eval, CommaForm.closeGoal, CommaForm.closing]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t => by_cases hk : t.kind = .rightParen <;> simp [hk, cutReply, CommaForm.offset]
  | parameters =>
    rw [CommaForm.right, eval_requiredRight (src := src) (kind := .rightParen) (by decide),
      CommaForm.closeGoal, CommaForm.closing]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t => by_cases hk : t.kind = .rightParen <;> simp [hk, cutReply, CommaForm.offset]
  | typeParameters =>
    rw [CommaForm.right, CommaForm.closeGoal, CommaForm.closing]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
    | error => simp [typeArgumentClose, Doc.eval, hs, cutReply]
    | ok t =>
      by_cases hk : t.kind = .greater
      · simp [typeArgumentClose, Doc.eval, hs, hk, cutReply, Derivation.append]
      · simp [typeArgumentClose, Doc.eval, hs, hk, cutReply, CommaForm.offset]

theorem eval_enclosed (form : CommaForm) (item : Body form.rule Node) :
    markReply form.rule form.label pos (Doc.eval (owner := form.rule) src.entry src.bytes call ctx pos
      (.map (fun (e : Enclosed (Items Node)) => (⟨e.span, e.value⟩ : Delimited))
        (.delimited (tok form.opening) (.commaItems item true true) form.right))) =
      enclosedReply form src ctx pos (fun p => Doc.eval src.entry src.bytes call ctx p item) := by
  rw [Doc.eval, Form.delimited, Doc.eval, Doc.eval, tok, Doc.eval, enclosedReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = form.opening
    · have he : left.kind ≠ .eof := by rw [hk]; cases form <;> decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, eval_commaItemsTail (src := src) _ rfl]
      simp only [commaCollect]
      cases hi : commaItemsTail src ctx (emptyArrayItems left.span.stop)
          (fun p => Doc.eval src.entry src.bytes call ctx p item) with
      | fail why =>
        cases why
        case miss => exact False.elim (commaItemsTail_committed hi)
        all_goals rfl
      | hit done next body =>
        simp only [cutReply, eval_enclosedClose (src := src), bindReply, enclosedFinish, commaItemsTail_span hi]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next form.closeGoal with
        | error => rfl
        | ok right =>
          by_cases ht : right.kind = form.closing <;> simp only [ht, ↓reduceIte] <;> rfl
    · simp [hk, markReply]

theorem eval_arguments :
    Doc.eval src.entry src.bytes call ctx pos arguments =
      argumentsReply src ctx pos (call .argument ctx) := by
  rw [arguments, Doc.eval_tag, ite_eq_left (by rfl)]
  have eq := eval_enclosed (src := src) (call := call) (ctx := ctx) (pos := pos)
    .arguments (.ref .argument)
  simp only [Doc.eval_ref] at eq
  exact eq

theorem run_incremental_arguments (d : Nat)
    (he : extra .arguments = true) :
    Read.run (incremental extra) src (d + 1) .arguments ctx pos =
      argumentsReply src ctx pos
        (Read.run (incremental extra) src d .argument ctx) := by
  rw [Read.incremental_step (body := arguments) he rfl (by decide), Read.eval]
  exact eval_arguments (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
