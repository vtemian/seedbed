import Spec.TypeScript.Full.MemberLook
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

def indexDelimiter (kind : TokenKind) : Bool := kind == .colon || kind == .comma

def indexMark (src : Source) (ctx : Context) (t : Token) : Bool :=
  if indexDelimiter t.kind then true
  else if t.kind = .question then
    match scan src t.span.stop .normal ctx.mode with
    | .error _ => false
    | .ok endToken => indexDelimiter endToken.kind || endToken.kind == .rightBracket
  else false

def indexFollowing (src : Source) (ctx : Context) (modified : Bool) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t => (modified && arrowName ctx t.kind) || indexMark src ctx t

def indexFirst (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t =>
    if t.kind = .ellipsis ∨ t.kind = .rightBracket then true
    else
      let modified := (modifierSelect t.kind).isSome
      (modified || arrowName ctx t.kind) && indexFollowing src ctx modified t.span.stop

def indexLook (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t => t.kind == .leftBracket && indexFirst src ctx t.span.stop

private def ending : Body .index_signature Token :=
  let delimiter : Body .index_signature Token := .choice (tok .colon) (tok .comma)
  .choice delimiter (.map Prod.snd (.seq (tok .question) (.choice delimiter (tok .rightBracket))))

private def word : Body .index_signature Token :=
  .choice (.map Prod.snd (.seq modifierToken referenceToken))
    (.map Prod.snd (.seq (.choice modifierToken referenceToken) ending))

private def first : Body .index_signature Token :=
  .choice (tok .ellipsis) (.choice (tok .rightBracket) word)

private def answer (start : Nat) (ok : Bool) : Reply Unit :=
  if ok then .hit () start {} else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat} {t : Token}

private theorem reference :
    eval (owner := .index_signature) src call ctx pos referenceToken =
      tokenChoice (fun x => arrowName ctx x.kind) src ctx pos := by
  rw [referenceToken, eval, eval, tokenChoice]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok x =>
    by_cases accept : NameRole.ordinary.accepts x.kind = true
    · simp [accept, NameRole.accepts_ne_eof accept, arrowName, jsxEscape]
    · simp [accept, arrowName]

private theorem ending_answer (hs : scan src pos .normal ctx.mode = .ok t) :
    lookReply start (eval src call ctx pos ending) = answer start (indexMark src ctx t) := by
  by_cases colon : t.kind = .colon
  · simp [ending, tok, eval, hs, colon, indexMark, indexDelimiter, lookReply, answer]
  by_cases comma : t.kind = .comma
  · simp [ending, tok, eval, hs, comma, indexMark, indexDelimiter, lookReply, answer]
  by_cases question : t.kind = .question
  case neg =>
    simp [ending, tok, eval, hs, colon, comma, question, indexMark, indexDelimiter, lookReply,
      Failure.speculate, answer]
  cases after : scan src t.span.stop .normal ctx.mode with
  | error =>
    simp [ending, tok, eval, hs, question, after, indexMark, indexDelimiter, lookReply,
      Failure.speculate, answer]
  | ok last =>
    by_cases c : last.kind = .colon
    · simp [ending, tok, eval, hs, question, after, c, indexMark, indexDelimiter, lookReply, answer]
    by_cases m : last.kind = .comma
    · simp [ending, tok, eval, hs, question, after, m, indexMark, indexDelimiter, lookReply, answer]
    by_cases b : last.kind = .rightBracket <;>
      simp [ending, tok, eval, hs, question, after, c, m, b, indexMark, indexDelimiter, lookReply,
        Failure.speculate, answer]

private theorem word_after (v : Token) (tr : Derivation) :
    lookReply start (bindReply (.hit v pos tr) fun _ p =>
      bindReply (eval src call ctx p ending) fun last q => .hit last q {}) =
        answer start (indexFollowing src ctx false pos) := by
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    simp [ending, tok, eval, hs, indexFollowing, bindReply, lookReply, Failure.speculate, answer]
  | ok t =>
    simp only [indexFollowing, hs, Bool.false_and, Bool.false_or]
    rw [← ending_answer hs]
    rw [import_bind_hit]
    cases eval src call ctx pos ending <;> rfl

private theorem word_answer (hs : scan src pos .normal ctx.mode = .ok t) :
    lookReply start (eval src call ctx pos word) = answer start
      (((modifierSelect t.kind).isSome || arrowName ctx t.kind) &&
        indexFollowing src ctx (modifierSelect t.kind).isSome t.span.stop) := by
  simp only [word, eval_choice, eval_map, eval_seq, eval_modifierToken, reference,
    bindReply_assoc, bindReply_pure, tokenChoice, hs]
  by_cases hm : (modifierSelect t.kind).isSome = true
  case neg =>
    by_cases hn : arrowName ctx t.kind = true
    · simp only [hm, hn, ↓reduceIte, choiceReply, Bool.false_or, Bool.true_and]
      exact word_after t {tokens := [t]}
    · simp [hm, hn, answer, choiceReply, bindReply, lookReply, Failure.speculate]
  · simp only [hm, ↓reduceIte, Bool.true_or, Bool.true_and]
    cases next : scan src t.span.stop .normal ctx.mode with
    | error =>
      simp [indexFollowing, next, choiceReply, bindReply, lookReply, Failure.speculate, answer]
    | ok x =>
      cases named : arrowName ctx x.kind with
      | true =>
        simp [indexFollowing, next, named, choiceReply, bindReply, lookReply, answer]
      | false =>
        have same : indexFollowing src ctx true t.span.stop =
            indexFollowing src ctx false t.span.stop := by simp [indexFollowing, next, named]
        rw [same]
        simp only [↓reduceIte, choiceReply, bindReply, next, named, Bool.false_eq_true]
        simp only [indexFollowing, next, Bool.false_and, Bool.false_or]
        rw [← ending_answer next]
        cases eval src call ctx t.span.stop ending <;> rfl

private theorem first_answer :
    lookReply start (eval src call ctx pos first) = answer start (indexFirst src ctx pos) := by
  rw [first, eval, tok, eval, indexFirst]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok x =>
    by_cases dots : x.kind = .ellipsis
    · simp [dots, answer, lookReply]
    by_cases right : x.kind = .rightBracket
    · simp [right, tok, eval, hs, answer, lookReply]
    simp only [dots, right, false_or, false_and, ↓reduceIte, eval_choice,
      eval_importToken (k := .rightBracket) (by decide), importToken, hs, choiceReply]
    exact word_answer hs

theorem eval_indexAhead :
    eval src call ctx pos indexAhead =
      if indexLook src ctx pos then .hit () pos {} else .fail .miss := by
  change eval src call ctx pos (.look (.seq (tok .leftBracket) first)) = _
  rw [eval_look, eval, tok, eval, indexLook]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok x =>
    by_cases bracket : x.kind = .leftBracket
    case neg => simp [bracket, lookReply, Failure.speculate]
    have hn : x.kind ≠ .eof := by rw [bracket]; decide
    simp only [ite_eq_left (And.intro bracket hn), beq_iff_eq.mpr bracket, Bool.true_and]
    have result := first_answer (start := pos) (src := src) (ctx := ctx)
      (call := call) (pos := x.span.stop)
    unfold answer at result
    cases hx : eval src call ctx x.span.stop first <;> rw [hx] at result <;> exact result

end Spec.TypeScript.Full
