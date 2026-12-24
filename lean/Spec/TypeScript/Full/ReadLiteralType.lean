import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Full.LiteralTypeRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos : Nat} {minus : Token}

theorem run_literalType_negative (d : Nat)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok minus) (hm : minus.kind = .minus) :
    Read.run grammar src (d + 1) .literal_type ctx pos =
      if numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes minus.span.stop) then
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes minus.span.stop .normal with
        | .error err => .fail (.lexical err)
        | .ok t =>
          if t.kind = .numericLiteral then negativeTypeHit ctx pos minus t "negative_number"
            (Node.inContext ctx t.span .numericLiteral (.derived (.derived .nil)))
          else if t.kind = .bigIntLiteral then negativeTypeHit ctx pos minus t "negative_bigint"
            (Node.inContext ctx t.span .bigIntLiteral (.derived .nil))
          else .fail .miss
      else .fail .miss := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos literalType = _
  cases ha : numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes minus.span.stop) <;>
    simp [literalType, literalTypeKeywords, literalTypeLeaves, leafChoices, Leaf.form,
      typeKeywordLeaf, numericLeaf, bigintLeaf, stringLeaf, negativeLiteral, Doc.eval_mapWithContext,
      tok, Doc.eval, hs, hm, ha]
  cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes minus.span.stop .normal
  case error => rfl
  rename_i t
  by_cases hn : t.kind = .numericLiteral
  · simp [hn]; rfl
  by_cases hb : t.kind = .bigIntLiteral
  · simp [hb]; rfl
  simp [hn, hb]

def negativeLiteralReply (src : Input) (ctx : Context) (pos : Nat) (minus : Token) : Reply Node :=
  if numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes minus.span.stop) then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes minus.span.stop .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .numericLiteral then negativeTypeHit ctx pos minus t "negative_number"
        (Node.inContext ctx t.span .numericLiteral (.derived (.derived .nil)))
      else if t.kind = .bigIntLiteral then negativeTypeHit ctx pos minus t "negative_bigint"
        (Node.inContext ctx t.span .bigIntLiteral (.derived .nil))
      else .fail .miss
  else .fail .miss

def literalTypeReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .minus then negativeLiteralReply src ctx pos t
    else unsignedLiteralReply ctx pos t

private theorem unsignedLiteral_result {call : Call Value} {t : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hm : t.kind ≠ .minus) :
    Doc.eval src.entry src.bytes call ctx pos literalType = unsignedLiteralReply ctx pos t := by
  simp [literalType, literalTypeKeywords, literalTypeLeaves, leafChoices, Leaf.form,
    typeKeywordLeaf, numericLeaf, bigintLeaf, stringLeaf, negativeLiteral, Doc.eval_mapWithContext,
    tok, Doc.eval, hs, hm, unsignedLiteralReply, ordinaryLiterals, List.find?_cons,
    invalidLiteralKeyword, literalTypeHit]
  by_cases hk : t.kind = .kwNull ∨ t.kind = .kwTrue ∨ t.kind = .kwFalse
  · by_cases he : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
      rcases hk with h | h | h <;> simp [h, he] <;> rfl
  obtain ⟨hnull, h⟩ := not_or.mp hk
  obtain ⟨ht, hf⟩ := not_or.mp h
  simp [hnull, ht, hf]
  by_cases hn : t.kind = .numericLiteral
  · simp [hn]; rfl
  by_cases hb : t.kind = .bigIntLiteral
  · simp [hb]; rfl
  by_cases hs : t.kind = .stringLiteral
  · simp [hs]; rfl
  by_cases hp : t.kind = .noSubstitutionTemplateLiteral
  · simp [hp]; rfl
  have no (k : TokenKind) (h : t.kind ≠ k) : (t.kind == k) = false := by
    apply Bool.eq_false_iff.mpr
    simp [h]
  simp [hn, hb, hs, hp, no _ hnull, no _ ht, no _ hf, no _ hn, no _ hb, no _ hs]

theorem run_literal_type (d : Nat) :
    Read.run grammar src (d + 1) .literal_type ctx pos = literalTypeReply src ctx pos := by
  unfold literalTypeReply
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos literalType = _
    simp only [literalType, literalTypeKeywords, List.foldr_cons, typeKeywordLeaf, Doc.eval,
      Form.mapWithContext, tok, Bool.false_eq_true, ↓reduceIte, hs]
    rfl
  | ok t =>
    by_cases hm : t.kind = .minus
    · simp only [ite_eq_left hm]
      exact run_literalType_negative (src := src) d hs hm
    · simp only [ite_eq_right hm]
      exact unsignedLiteral_result (src := src) (call := Read.run grammar src d) hs hm

end Spec.TypeScript.Full.Read
