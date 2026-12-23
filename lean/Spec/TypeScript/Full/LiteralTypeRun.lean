import Spec.TypeScript.Full.LiteralTypeEval
import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

def literalTypeHit (ctx : Context) (pos : Nat) (t : Token) (label : String)
    (child : Node) : Reply Node :=
  .hit (Node.inContext ctx t.span .literalType (.child child .nil)) t.span.stop
    ⟨[t], [⟨.literal_type, label, pos, t.span.stop⟩]⟩

def invalidLiteralKeyword (ctx : Context) (t : Token) : Bool :=
  if t.kind = .kwNull ∨ t.kind = .kwTrue ∨ t.kind = .kwFalse then
    !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)
  else false

def unsignedLiteralReply (ctx : Context) (pos : Nat) (t : Token) : Reply Node :=
  if t.kind = .noSubstitutionTemplateLiteral then
    literalTypeHit ctx pos t "template"
      (Node.inContext ctx t.span .noSubstitutionTemplateLiteral templateFields)
  else
    match ordinaryLiterals.find? (fun leaf => t.kind == leaf.token) with
    | none => .fail .miss
    | some leaf =>
      if invalidLiteralKeyword ctx t then .fail (.syntaxError t.span.start)
      else literalTypeHit ctx pos t leaf.label.val
        (Node.inContext ctx t.span leaf.kind (leaf.fields t))

def negativeLiteralReply (src : Source) (ctx : Context) (pos : Nat) (minus : Token) : Reply Node :=
  if numberAhead src minus.span.stop then
    match scan src minus.span.stop .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .numericLiteral then negativeTypeHit ctx pos minus t "negative_number"
        (Node.inContext ctx t.span .numericLiteral (.derived (.derived .nil)))
      else if t.kind = .bigIntLiteral then negativeTypeHit ctx pos minus t "negative_bigint"
        (Node.inContext ctx t.span .bigIntLiteral (.derived .nil))
      else .fail .miss
  else .fail .miss

def literalTypeReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .minus then negativeLiteralReply src ctx pos t
    else unsignedLiteralReply ctx pos t

variable {src : Source} {ctx : Context} {pos : Nat}

private theorem unsignedLiteral_result {call : Call Value} {t : Token}
    (hs : scan src pos .normal ctx.mode = .ok t) (hm : t.kind ≠ .minus) :
    eval src call ctx pos literalType = unsignedLiteralReply ctx pos t := by
  simp [literalType, literalTypeKeywords, literalTypeLeaves, leafChoices, Leaf.form,
    typeKeywordLeaf, numericLeaf, bigintLeaf, stringLeaf, negativeLiteral, eval_mapWithContext,
    tok, eval, hs, hm, unsignedLiteralReply, ordinaryLiterals, List.find?_cons,
    invalidLiteralKeyword, literalTypeHit]
  by_cases hk : t.kind = .kwNull ∨ t.kind = .kwTrue ∨ t.kind = .kwFalse
  · by_cases he : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
      rcases hk with h | h | h <;> simp [h, he] <;> rfl
  obtain ⟨hnull, h⟩ := not_or.mp hk
  obtain ⟨ht, hf⟩ := not_or.mp h
  simp [hnull, ht, hf]
  by_cases hn : t.kind = .numericLiteral
  · simp [hn] <;> rfl
  by_cases hb : t.kind = .bigIntLiteral
  · simp [hb] <;> rfl
  by_cases hs : t.kind = .stringLiteral
  · simp [hs] <;> rfl
  by_cases hp : t.kind = .noSubstitutionTemplateLiteral
  · simp [hp] <;> rfl
  have no (k : TokenKind) (h : t.kind ≠ k) : (t.kind == k) = false := by
    apply Bool.eq_false_iff.mpr
    simp [h]
  simp [hn, hb, hs, hp, no _ hnull, no _ ht, no _ hf, no _ hn, no _ hb, no _ hs]

theorem run_literal_type (d : Nat) :
    run grammar src (d + 1) .literal_type ctx pos = literalTypeReply src ctx pos := by
  unfold literalTypeReply
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    change eval src (run grammar src d) ctx pos literalType = _
    simp only [literalType, literalTypeKeywords, List.foldr_cons, typeKeywordLeaf, eval,
      Form.mapWithContext, tok, Bool.false_eq_true, ↓reduceIte, hs]
    rfl
  | ok t =>
    by_cases hm : t.kind = .minus
    · simp only [ite_eq_left hm]
      exact run_literalType_negative d hs hm
    · simp only [ite_eq_right hm]
      exact unsignedLiteral_result (call := run grammar src d) hs hm

end Spec.TypeScript.Full
