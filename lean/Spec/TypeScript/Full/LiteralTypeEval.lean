import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d : Nat} {minus : Token}

theorem literalType_child {value : Node} {stop : Nat} {tr : Derivation}
    (hit : run grammar src (d + 1) .literal_type ctx pos = .hit value stop tr) :
    ∃ n, value = Node.inContext ctx n.span .literalType (.child n .nil) ∧
      value.children = [n] ∧ value.span = n.span := by
  change eval src (run grammar src d) ctx pos literalType = _ at hit
  rw [literalType, eval_mapWithContext_hit] at hit
  obtain ⟨n, _, rfl⟩ := hit
  exact ⟨n, rfl, rfl, rfl⟩

def negativeTypeHit (ctx : Context) (pos : Nat) (minus t : Token) (label : String)
    (child : Node) : Reply Node :=
  let span : Span := ⟨minus.span.start, t.span.stop⟩
  let unary := Node.inContext ctx span .prefixUnaryExpression
    (.token .minus (by decide) (.child child .nil))
  .hit (Node.inContext ctx span .literalType (.child unary .nil)) t.span.stop
    ⟨[minus, t], [⟨.literal_type, label, pos, t.span.stop⟩]⟩

theorem run_literalType_negative (d : Nat)
    (hs : scan src pos .normal ctx.mode = .ok minus) (hm : minus.kind = .minus) :
    run grammar src (d + 1) .literal_type ctx pos =
      if numberAhead src minus.span.stop then
        match scan src minus.span.stop .normal ctx.mode with
        | .error err => .fail (.lexical err)
        | .ok t =>
          if t.kind = .numericLiteral then negativeTypeHit ctx pos minus t "negative_number"
            (Node.inContext ctx t.span .numericLiteral (.derived (.derived .nil)))
          else if t.kind = .bigIntLiteral then negativeTypeHit ctx pos minus t "negative_bigint"
            (Node.inContext ctx t.span .bigIntLiteral (.derived .nil))
          else .fail .miss
      else .fail .miss := by
  change eval src (run grammar src d) ctx pos literalType = _
  cases ha : numberAhead src minus.span.stop <;>
    simp [literalType, literalTypeKeywords, literalTypeLeaves, leafChoices, Leaf.form,
      typeKeywordLeaf, numericLeaf, bigintLeaf, stringLeaf, negativeLiteral, eval_mapWithContext,
      tok, eval, hs, hm, ha]
  cases ht : scan src minus.span.stop .normal ctx.mode
  case error => rfl
  rename_i t
  by_cases hn : t.kind = .numericLiteral
  · simp [hn]; rfl
  by_cases hb : t.kind = .bigIntLiteral
  · simp [hb]; rfl
  simp [hn, hb]

end Spec.TypeScript.Full
