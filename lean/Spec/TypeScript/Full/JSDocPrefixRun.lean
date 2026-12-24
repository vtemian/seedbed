import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def docBangChild (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if bangReferenceName t.kind then
      choiceReply (call .type_reference ctx pos) (call .primary_type ctx pos)
    else call .primary_type ctx pos

def docQuestionHole (k : TokenKind) : Bool := k == .rightBracket || k == .colon

def docQuestionChild (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  if ctx.flags.typeProbe then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t => if docQuestionHole t.kind then .hit (Node.missingType ctx pos) pos {}
      else call .type ctx pos
  else call .type ctx pos

def docQuestionAfter (src : Read.Input) (ctx : Context) (pos : Nat) (t : Token)
    (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .typeDelimiter with
  | .error e => .fail (.lexical e)
  | .ok next =>
    if unknownBoundary next.kind then
      .hit (Node.inContext ctx t.span .jSDocUnknownType .nil) t.span.stop
        ⟨[t], [⟨.jsdoc_question_type, "unknown", pos, t.span.stop⟩]⟩
    else docFinish ctx pos true t (docQuestionChild src ctx t.span.stop call)

def docPrefixReply (src : Read.Input) (ctx : Context) (pos : Nat) (question : Bool)
    (call : Call Value) : Reply Node :=
  let goal := if question then Goal.typeDelimiter else .normal
  let opener := if question then TokenKind.question else .bang
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = opener then
      if question then docQuestionAfter src ctx pos t call
      else docFinish ctx pos false t (constituentReply src ctx t.span.stop .intersection
        (docBangChild src ctx t.span.stop call))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem bangChild :
    Doc.eval src.entry src.bytes call ctx pos bangOperand = constituentReply src ctx pos .intersection
      (docBangChild src ctx pos call) := by
  rw [bangOperand, eval_constituentReply (src := src), docBangChild, Doc.eval_choice]
  simp only [Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    cases hk : bangReferenceName t.kind <;> cases ht : call .type_reference ctx pos <;>
      simp [hk, ht, choiceReply, Derivation.append]

theorem eval_docBang :
    Doc.eval src.entry src.bytes call ctx pos jsdocNonNullableType = docPrefixReply src ctx pos false call := by
  rw [jsdocNonNullableType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval]
  simp only [docPrefixReply, Bool.false_eq_true, ↓reduceIte]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .bang
    case neg => simp [hk, markReply]
    have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [Doc.eval_cut, bangChild, docFinish]
    cases cutReply t.span.stop (constituentReply src ctx t.span.stop .intersection
      (docBangChild src ctx t.span.stop call)) <;> rfl

private def operand : Body .jsdoc_question_type Node :=
  .choice (missingTypeAt (.guard (fun _ t =>
    t.kind == .rightBracket || t.kind == .colon) (.peek .normal))) (.ref .type)

private theorem questionChild :
    Doc.eval src.entry src.bytes call ctx pos operand = docQuestionChild src ctx pos call := by
  rw [operand, Doc.eval_choice, Doc.eval_ref, docQuestionChild]
  cases hp : ctx.flags.typeProbe with
  | false => simp [missingTypeAt, Doc.eval, hp, choiceReply]
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [missingTypeAt, Doc.eval, hp, hs, choiceReply]
    | ok t =>
      cases hk : docQuestionHole t.kind <;>
        simp only [missingTypeAt, Doc.eval, hp, hs, ← show docQuestionHole t.kind =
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
    Doc.eval src.entry src.bytes call ctx pos jsdocQuestionType = docPrefixReply src ctx pos true call := by
  change Doc.eval src.entry src.bytes call ctx pos (.choice unknown nullable) = _
  rw [Doc.eval_choice, unknown, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval,
    nullable, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval]
  simp only [docPrefixReply, ↓reduceIte, token, Doc.eval_cut, questionChild]
  rw [Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .question
    case neg => simp [hk, markReply, choiceReply]
    have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, docQuestionAfter]
    rw [Doc.eval, Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .typeDelimiter with
    | error => rfl
    | ok next =>
      simp only
      cases unknownBoundary next.kind with
      | true => rfl
      | false =>
        simp only [↓reduceIte, markReply, choiceReply, docFinish]
        cases cutReply t.span.stop (docQuestionChild src ctx t.span.stop call) <;> rfl

theorem run_incremental_jsdoc_question_type (d : Nat) (on : extra .jsdoc_question_type = true) :
    Read.run (incremental extra) src (d + 1) .jsdoc_question_type ctx pos =
      docPrefixReply src ctx pos true (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := jsdocQuestionType) on rfl (by decide), Read.eval]
  exact eval_docQuestion (src := src) (call := Read.run (incremental extra) src d)

theorem run_incremental_jsdoc_non_nullable_type (d : Nat)
    (on : extra .jsdoc_non_nullable_type = true) :
    Read.run (incremental extra) src (d + 1) .jsdoc_non_nullable_type ctx pos =
      docPrefixReply src ctx pos false (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := jsdocNonNullableType) on rfl (by decide), Read.eval]
  exact eval_docBang (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
