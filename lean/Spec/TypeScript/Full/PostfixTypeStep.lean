import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.PostfixTypeEval
import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.TypeCloseRun

namespace Spec.TypeScript.Full

open Initial

inductive PostfixForm where
  | array | index | nullable | nonNullable

def postfixFollows (src : Read.Input) (ctx : Context) (pos : Nat)
    (question : Bool) : Except Diagnostic Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e =>
    if question then
      .ok ((malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode).any
        (· != .privateName))
    else .error e
  | .ok t => .ok (typeAheadAt src ctx t)

def postfixRoute (src : Read.Input) (ctx : Context) (t : Token) :
    Except Diagnostic (Option PostfixForm) :=
  if t.precedingLineBreak then .ok none
  else if t.kind = .bang then .ok (some .nonNullable)
  else if t.kind = .question then
    match postfixFollows src ctx t.span.stop true with
    | .error e => .error e
    | .ok true => .ok none
    | .ok false => .ok (some .nullable)
  else if t.kind = .leftBracket then
    match postfixFollows src ctx t.span.stop false with
    | .error e => .error e
    | .ok true => .ok (some .index)
    | .ok false => .ok (some .array)
  else .ok none

def postfixClose (pos : Nat) (left : Token) (index : Option Node) (first : Derivation)
    (close : Reply Token) : Reply TypeSuffix :=
  match close with
  | .fail why => .fail why
  | .hit right stop last =>
    let label := if index.isSome then "indexed" else "array"
    .hit (.bracket ⟨index, right.span.stop⟩) stop
      ⟨left :: (first.tokens ++ last.tokens),
        ⟨.postfix_type, label, pos, stop⟩ :: (first.marks ++ last.marks)⟩

def postfixIndex (src : Read.Input) (ctx : Context) (pos : Nat) (left : Token)
    (child : Reply Node) : Reply TypeSuffix :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit index stop tr => postfixClose pos left (some index) tr
      (typeCloseReply src ctx stop .rightBracket)

def postfixApply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (t : Token) : PostfixForm → Reply TypeSuffix
  | .array => postfixClose pos t none {} (typeCloseReply src ctx t.span.stop .rightBracket)
  | .index => postfixIndex src ctx pos t (call .type ctx t.span.stop)
  | .nullable => .hit (.nullable t.span.stop) t.span.stop
      ⟨[t], [⟨.postfix_type, "nullable", pos, t.span.stop⟩]⟩
  | .nonNullable => .hit (.nonNullable t.span.stop) t.span.stop
      ⟨[t], [⟨.postfix_type, "non_nullable", pos, t.span.stop⟩]⟩

def postfixStep (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) : Reply TypeSuffix :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match postfixRoute src ctx t with
    | .error e => .fail (.lexical e)
    | .ok none => .fail .miss
    | .ok (some form) => postfixApply src ctx pos call t form

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private theorem index_decision :
    Doc.eval src.entry src.bytes call ctx pos indexTypeStart =
      match postfixFollows src ctx pos false with
      | .error e => .fail (.lexical e)
      | .ok true => .hit () pos {}
      | .ok false => .fail .miss := by
  unfold indexTypeStart postfixFollows
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [typeStart, groupedTypeStart, Doc.eval, tok, hs, Failure.speculate]
  | ok t =>
    rw [typeStart_result (src := src) hs]
    dsimp only
    cases typeAheadAt src ctx t <;> rfl

private theorem bracket_step (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .leftBracket) (hb : t.precedingLineBreak = false) :
    Doc.eval src.entry src.bytes call ctx pos postfixTypeTail =
      match postfixFollows src ctx t.span.stop false with
      | .error e => .fail (.lexical e)
      | .ok true => postfixApply src ctx pos call t .index
      | .ok false => postfixApply src ctx pos call t .array := by
  have openHit : Doc.eval (owner := .postfix_type) src.entry src.bytes call ctx pos (postfixToken .leftBracket) =
      .hit t t.span.stop {tokens := [t]} := by simp [postfixToken, tok, Doc.eval, hs, hk, hb]
  have close (p : Nat) : Doc.eval src.entry src.bytes call ctx p typeBracketClose =
      typeCloseReply src ctx p .rightBracket :=
    eval_typeCloseReply (src := src) (kind := .rightBracket) (by decide)
  rw [postfixTypeTail, Doc.eval_choice, Doc.eval, typeBracketTail, Doc.eval_choice,
    indexedTypeTail, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, openHit]
  dsimp only
  rw [Doc.eval, index_decision]
  cases ahead : postfixFollows src ctx t.span.stop false with
  | error => rfl
  | ok yes =>
    cases yes with
    | false =>
      rw [arrayTypeTail, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, openHit]
      dsimp only [postfixApply]
      rw [close]
      cases he : typeCloseReply src ctx t.span.stop .rightBracket with
      | fail why => cases why <;> first | rfl | exact False.elim (typeCloseReply_committed he)
      | hit => rfl
    | true =>
      dsimp only [postfixApply, postfixIndex]
      rw [Doc.eval, Doc.eval_cut, Doc.eval_ref]
      cases child : call .type ctx t.span.stop with
      | fail why => cases why <;> rfl
      | hit value q tr =>
        dsimp only [cutReply]
        rw [close]
        cases he : typeCloseReply src ctx q .rightBracket with
        | fail why => cases why <;> first | rfl | exact False.elim (typeCloseReply_committed he)
        | hit => rfl

private theorem question_step (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .question) (hb : t.precedingLineBreak = false) :
    Doc.eval src.entry src.bytes call ctx pos postfixTypeTail =
      match postfixFollows src ctx t.span.stop true with
      | .error e => .fail (.lexical e)
      | .ok true => .fail .miss
      | .ok false => postfixApply src ctx pos call t .nullable := by
  rw [postfixTypeTail_question (src := src) hs hk hb, postfixFollows]
  cases he : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error =>
    rw [typeAhead_error (src := src) he]
    cases (malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop) ctx.mode).any
        (· != .privateName) <;> rfl
  | ok next =>
    rw [typeAhead_result (src := src) he]
    dsimp only
    cases typeAheadAt src ctx next <;> rfl

theorem eval_postfixStep : Doc.eval src.entry src.bytes call ctx pos postfixTypeTail = postfixStep src ctx call pos := by
  rw [postfixStep]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp [postfixTypeTail, typeBracketTail, indexedTypeTail, Doc.eval, postfixToken, tok, hs] <;> rfl
  | ok t =>
    dsimp only
    rw [postfixRoute]
    cases hb : t.precedingLineBreak with
    | true => exact postfixTypeTail_lineBreak (src := src) hs hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases bang : t.kind = .bang
      · rw [ite_eq_left bang]
        exact postfixTypeTail_bang (src := src) hs bang hb
      rw [ite_eq_right bang]
      by_cases question : t.kind = .question
      · rw [ite_eq_left question, question_step (src := src) hs question hb]
        cases postfixFollows src ctx t.span.stop true with
        | error => rfl
        | ok yes => cases yes <;> rfl
      rw [ite_eq_right question]
      by_cases bracket : t.kind = .leftBracket
      · rw [ite_eq_left bracket, bracket_step (src := src) hs bracket hb]
        cases postfixFollows src ctx t.span.stop false with
        | error => rfl
        | ok yes => cases yes <;> rfl
      simp [bracket, postfixTypeTail, typeBracketTail, indexedTypeTail, arrayTypeTail,
        nonNullableTail, nullableTail, postfixToken, tok, Doc.eval, hs, question, bang] <;> rfl

end Spec.TypeScript.Full
