import Spec.TypeScript.Full.RelationalRest

namespace Spec.TypeScript.Full

open Initial

def relationalInstanceof : Infix .relational := ⟨⟨"instanceof", by decide⟩, .kwInstanceof⟩

def relationalIn : Infix .relational := ⟨⟨"in", by decide⟩, .kwIn⟩

def relationalKeywords (allowIn : Bool) : List (Infix .relational) :=
  relationalInstanceof :: (if allowIn then [relationalIn] else [])

def comparisonResult (ctx : Context) (pos : Nat) (op : Infix .relational)
    (t : Token) (right : Reply Node) : Reply (Node → Node) :=
  if op.op.escaped t then .fail (.syntaxError t.span.start)
  else binaryRight ctx pos op t right

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

theorem keep_comparison (op : Infix .relational) (a : Reply Node) (b : Reply (Node → Node)) :
    choiceReply (binaryRight ctx pos op t a) b = binaryRight ctx pos op t a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem keep_comparisonResult (op : Infix .relational) (a : Reply Node) (b : Reply (Node → Node)) :
    choiceReply (comparisonResult ctx pos op t a) b = comparisonResult ctx pos op t a := by
  unfold comparisonResult
  split
  · rfl
  · exact keep_comparison op a b

private theorem eval_allowed (op : BinaryOp) (hs : scan src pos .normal ctx.mode = .ok t) :
    eval (owner := .relational) src call ctx pos
      (if op = .kwIn then .guard (fun c _ => c.flags.allowIn) (tok op.token) else tok op.token) =
      if t.kind = op.token ∧ (op = .kwIn → ctx.flags.allowIn = true) then
        .hit t t.span.stop {tokens := [t]}
      else .fail .miss := by
  by_cases keyword : op = .kwIn
  · subst op
    cases allow : ctx.flags.allowIn <;>
      by_cases h : t.kind = BinaryOp.kwIn.token <;>
        simp [tok, eval, hs, allow, h, BinaryOp.token_ne_eof]
  · by_cases h : t.kind = op.token <;>
      simp [tok, eval, hs, keyword, h, BinaryOp.token_ne_eof]

private theorem eval_keywordTail (op : Infix .relational) (on : enabled .relational op.label ctx = true)
    (word : op.op = .kwIn ∨ op.op = .kwInstanceof)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (op.tail (.ref .shift)) =
      if t.kind = op.op.token ∧ (op.op = .kwIn → ctx.flags.allowIn = true) then
        comparisonResult ctx pos op t (call .shift ctx t.span.stop)
      else .fail .miss := by
  simp only [Infix.tail, ite_eq_left word]
  rw [eval_tag, ite_eq_left on, eval_mapWithContext, eval, eval, eval_allowed op.op hs]
  by_cases h : t.kind = op.op.token ∧ (op.op = .kwIn → ctx.flags.allowIn = true)
  case neg => simp only [ite_eq_right h]; rfl
  simp only [ite_eq_left h, comparisonResult]
  cases op.op.escaped t with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_cut, eval_ref, binaryRight]
    cases cutReply t.span.stop (call .shift ctx t.span.stop) <;> rfl

theorem eval_relationalKeywords (hs : scan src pos .normal ctx.mode = .ok t) :
    choiceReply (eval src call ctx pos (relationalInstanceof.tail (.ref .shift)))
      (eval src call ctx pos (relationalIn.tail (.ref .shift))) =
      match (relationalKeywords ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) with
      | none => .fail .miss
      | some op => comparisonResult ctx pos op t (call .shift ctx t.span.stop) := by
  rw [eval_keywordTail (ctx := ctx) relationalInstanceof rfl (.inr rfl) hs,
    eval_keywordTail (ctx := ctx) relationalIn rfl (.inl rfl) hs]
  have first : (relationalInstanceof.op = .kwIn → ctx.flags.allowIn = true) ↔ True := by
    simp [show relationalInstanceof.op ≠ .kwIn by decide]
  have last : (relationalIn.op = .kwIn → ctx.flags.allowIn = true) ↔ ctx.flags.allowIn = true := by
    simp [show relationalIn.op = .kwIn by rfl]
  have instanceToken : relationalInstanceof.op.token = .kwInstanceof := rfl
  have inToken : relationalIn.op.token = .kwIn := rfl
  simp only [first, last, instanceToken, inToken, and_true]
  by_cases inst : t.kind = .kwInstanceof
  · simp [inst, relationalKeywords, List.find?_cons, instanceToken, keep_comparisonResult]
  cases allow : ctx.flags.allowIn <;> by_cases kw : t.kind = .kwIn <;>
    simp [inst, kw, relationalKeywords, List.find?_cons, instanceToken, inToken, choiceReply]

end Spec.TypeScript.Full
