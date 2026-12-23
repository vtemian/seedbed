import Spec.TypeScript.Full.ConstituentRun
import Spec.TypeScript.Full.JSDocTypeEval

namespace Spec.TypeScript.Full

open Initial

def Node.jsdocPrefix (ctx : Context) (question : Bool) (start : Nat) (child : Node) : Node :=
  let span : Span := ⟨start, child.span.stop⟩
  if question then Node.inContext ctx span .jSDocNullableType (.child child (.flag false .nil))
  else Node.inContext ctx span .jSDocNonNullableType (.child child (.flag false .nil))

def docFinish (ctx : Context) (pos : Nat) (question : Bool) (t : Token)
    (child : Reply Node) : Reply Node :=
  match cutReply t.span.stop child with
  | .fail why => .fail why
  | .hit value stop tr =>
    let rule := if question then Rule.jsdoc_question_type else .jsdoc_non_nullable_type
    let label := if question then "nullable" else "bang"
    .hit (Node.jsdocPrefix ctx question t.span.start value) stop
      ⟨t :: tr.tokens, ⟨rule, label, pos, stop⟩ :: tr.marks⟩

def docBangChild (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if bangReferenceName t.kind then
      choiceReply (call .type_reference ctx pos) (call .primary_type ctx pos)
    else call .primary_type ctx pos

def docQuestionHole (k : TokenKind) : Bool := k == .rightBracket || k == .colon

def docQuestionChild (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  if ctx.flags.typeProbe then
    match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t => if docQuestionHole t.kind then .hit (Node.missingType ctx pos) pos {}
      else call .type ctx pos
  else call .type ctx pos

def docQuestionAfter (src : Source) (ctx : Context) (pos : Nat) (t : Token)
    (call : Call Value) : Reply Node :=
  match scan src t.span.stop .typeDelimiter ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok next =>
    if unknownBoundary next.kind then
      .hit (Node.inContext ctx t.span .jSDocUnknownType .nil) t.span.stop
        ⟨[t], [⟨.jsdoc_question_type, "unknown", pos, t.span.stop⟩]⟩
    else docFinish ctx pos true t (docQuestionChild src ctx t.span.stop call)

def docPrefixReply (src : Source) (ctx : Context) (pos : Nat) (question : Bool)
    (call : Call Value) : Reply Node :=
  let goal := if question then Goal.typeDelimiter else .normal
  let opener := if question then TokenKind.question else .bang
  match scan src pos goal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = opener then
      if question then docQuestionAfter src ctx pos t call
      else docFinish ctx pos false t (constituentReply src ctx t.span.stop .intersection
        (docBangChild src ctx t.span.stop call))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem bangChild :
    eval src call ctx pos bangOperand = constituentReply src ctx pos .intersection
      (docBangChild src ctx pos call) := by
  rw [bangOperand, eval_constituentReply, docBangChild, eval_choice, eval, eval, eval, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [eval_ref]
    cases bangReferenceName t.kind <;> cases call .type_reference ctx pos <;>
      simp [choiceReply, Derivation.append]

theorem eval_docBang :
    eval src call ctx pos jsdocNonNullableType = docPrefixReply src ctx pos false call := by
  rw [jsdocNonNullableType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval]
  simp only [docPrefixReply, Bool.false_eq_true, ↓reduceIte]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .bang
    case neg => simp [hk, markReply]
    have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [eval_cut, bangChild, docFinish]
    cases cutReply t.span.stop (constituentReply src ctx t.span.stop .intersection
      (docBangChild src ctx t.span.stop call)) <;> rfl

private def operand : Body .jsdoc_question_type Node :=
  .choice (missingTypeAt (.guard (fun _ t =>
    t.kind == .rightBracket || t.kind == .colon) (.peek .normal))) (.ref .type)

private theorem questionChild :
    eval src call ctx pos operand = docQuestionChild src ctx pos call := by
  rw [operand, eval_choice, eval_ref, docQuestionChild]
  cases hp : ctx.flags.typeProbe with
  | false => simp [missingTypeAt, eval, hp, choiceReply]
  | true =>
    cases hs : scan src pos .normal ctx.mode with
    | error => simp [missingTypeAt, eval, hp, hs, choiceReply]
    | ok t =>
      cases hk : docQuestionHole t.kind <;>
        simp only [missingTypeAt, eval, hp, hs, ← show docQuestionHole t.kind =
          (t.kind == .rightBracket || t.kind == .colon) by rfl, hk, ↓reduceIte] <;> rfl

private def token : Body .jsdoc_question_type Token := .tok .typeDelimiter .question

private def unknown : Body .jsdoc_question_type Node :=
  .tag ⟨"unknown", by decide⟩ (.mapWithContext (fun ctx (t, _) =>
      Node.inContext ctx t.span .jSDocUnknownType .nil)
    (.seq token (.guard (fun _ t => unknownBoundary t.kind) (.peek .typeDelimiter))))

private def nullable : Body .jsdoc_question_type Node :=
  .tag ⟨"nullable", by decide⟩ (.mapWithContext (fun ctx (t, n) =>
      Node.inContext ctx ⟨t.span.start, n.span.stop⟩ .jSDocNullableType (.child n (.flag false .nil)))
    (.seq token (.cut operand)))

theorem eval_docQuestion :
    eval src call ctx pos jsdocQuestionType = docPrefixReply src ctx pos true call := by
  change eval src call ctx pos (.choice unknown nullable) = _
  rw [eval_choice, unknown, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    nullable, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval]
  simp only [docPrefixReply, ↓reduceIte, token, eval_cut, questionChild]
  rw [eval]
  cases hs : scan src pos .typeDelimiter ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .question
    case neg => simp [hk, markReply, choiceReply, eval, hs]
    have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, docQuestionAfter]
    rw [eval, eval]
    cases scan src t.span.stop .typeDelimiter ctx.mode with
    | error => rfl
    | ok next =>
      cases unknownBoundary next.kind with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, markReply, choiceReply, docFinish]
        cases cutReply t.span.stop (docQuestionChild src ctx t.span.stop call) <;> rfl

theorem run_incremental_jsdoc_question_type (d : Nat) (on : extra .jsdoc_question_type = true) :
    run (incremental extra) src (d + 1) .jsdoc_question_type ctx pos =
      docPrefixReply src ctx pos true (run (incremental extra) src d) := by
  rw [run, incremental_step (body := jsdocQuestionType) on rfl]
  exact eval_docQuestion (call := run (incremental extra) src d)

theorem run_incremental_jsdoc_non_nullable_type (d : Nat)
    (on : extra .jsdoc_non_nullable_type = true) :
    run (incremental extra) src (d + 1) .jsdoc_non_nullable_type ctx pos =
      docPrefixReply src ctx pos false (run (incremental extra) src d) := by
  rw [run, incremental_step (body := jsdocNonNullableType) on rfl]
  exact eval_docBang (call := run (incremental extra) src d)

end Spec.TypeScript.Full
