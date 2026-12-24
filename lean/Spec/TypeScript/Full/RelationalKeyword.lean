import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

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

private theorem eval_allowed (op : BinaryOp) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval (owner := .relational) src.entry src.bytes call ctx pos
      (if op = .kwIn then .guard (fun c _ => c.flags.allowIn) (tok op.token) else tok op.token) =
      if t.kind = op.token ∧ (op = .kwIn → ctx.flags.allowIn = true) then
        .hit t t.span.stop {tokens := [t]}
      else .fail .miss := by
  by_cases keyword : op = .kwIn
  · subst op
    cases allow : ctx.flags.allowIn <;>
      by_cases h : t.kind = BinaryOp.kwIn.token <;>
        simp [tok, Doc.eval, hs, allow, h, BinaryOp.token_ne_eof]
  · by_cases h : t.kind = op.token <;>
      simp [tok, Doc.eval, hs, keyword, h, BinaryOp.token_ne_eof]

private theorem eval_keywordTail (op : Infix .relational) (on : enabled .relational op.label ctx = true)
    (word : op.op = .kwIn ∨ op.op = .kwInstanceof)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (op.tail (.ref .shift)) =
      if t.kind = op.op.token ∧ (op.op = .kwIn → ctx.flags.allowIn = true) then
        comparisonResult ctx pos op t (call .shift ctx t.span.stop)
      else .fail .miss := by
  simp only [Infix.tail, ite_eq_left word]
  rw [Doc.eval_tag, ite_eq_left on, Doc.eval_mapWithContext, Doc.eval, Doc.eval, eval_allowed (src := src) op.op hs]
  by_cases h : t.kind = op.op.token ∧ (op.op = .kwIn → ctx.flags.allowIn = true)
  case neg => simp only [ite_eq_right h]; rfl
  simp only [ite_eq_left h, comparisonResult]
  cases op.op.escaped t with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Doc.eval_cut, Doc.eval_ref, binaryRight]
    cases cutReply t.span.stop (call .shift ctx t.span.stop) <;> rfl

theorem eval_relationalKeywords (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    choiceReply (Doc.eval src.entry src.bytes call ctx pos (relationalInstanceof.tail (.ref .shift)))
      (Doc.eval src.entry src.bytes call ctx pos (relationalIn.tail (.ref .shift))) =
      match (relationalKeywords ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) with
      | none => .fail .miss
      | some op => comparisonResult ctx pos op t (call .shift ctx t.span.stop) := by
  rw [eval_keywordTail (src := src) (ctx := ctx) relationalInstanceof rfl (.inr rfl) hs,
    eval_keywordTail (src := src) (ctx := ctx) relationalIn rfl (.inl rfl) hs]
  have first : (relationalInstanceof.op = .kwIn → ctx.flags.allowIn = true) ↔ True := by
    simp [show relationalInstanceof.op ≠ .kwIn by decide]
  have last : (relationalIn.op = .kwIn → ctx.flags.allowIn = true) ↔ ctx.flags.allowIn = true := by
    simp [show relationalIn.op = .kwIn by rfl]
  have instanceToken : relationalInstanceof.op.token = .kwInstanceof := rfl
  have inToken : relationalIn.op.token = .kwIn := rfl
  simp only [first, last, instanceToken, inToken, and_true]
  by_cases inst : t.kind = .kwInstanceof
  · simp [inst, relationalKeywords, instanceToken, keep_comparisonResult]
  cases allow : ctx.flags.allowIn <;> by_cases kw : t.kind = .kwIn <;>
    simp [inst, kw, relationalKeywords, instanceToken, inToken, choiceReply]

end Spec.TypeScript.Full
