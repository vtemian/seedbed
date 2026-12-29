import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.PowerEval
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {value : Node} {tr : Derivation}

theorem missingExpression_result {r : Rule} :
    Doc.eval src.entry src.bytes call ctx pos (missingExpression (r := r)) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t => .fail (.syntaxError (if t.kind == .eof then pos else t.span.start)) := by
  cases h : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;>
    simp [missingExpression, Doc.eval_mapWithContext, Doc.eval, h, Node.inContext, Node.span]

theorem typeAssertion_tsx (mode : ctx.mode = .tsx) :
    Doc.eval src.entry src.bytes call ctx pos typeAssertion = .fail .miss := by
  rw [typeAssertion, Doc.eval_tag]
  simp [enabled, Rule.alts, group, mode]

theorem typeAssertion_hit
    (hit : Read.run grammar src (d + 1) .type_assertion ctx pos = .hit value stop tr) :
    ctx.mode = .ts ∧ ∃ left ty q first right operand last,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .less ∧
      Read.run grammar src d .type ctx left.span.stop = .hit ty q first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .typeDelimiter = .ok right ∧ right.kind = .greater ∧
      Read.run grammar src d .unary_expression ctx right.span.stop = .hit operand stop last ∧
      value = Node.inContext ctx ⟨left.span.start, operand.span.stop⟩ .typeAssertionExpression
        (.child ty (.child operand .nil)) ∧
      tr = ⟨left :: (first.tokens ++ right :: last.tokens),
        ⟨.type_assertion, "angle", pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  rw [Read.run_angle (body := typeAssertion) rfl rfl, Read.eval] at hit
  split at hit
  case isFalse => contradiction
  obtain ⟨hen, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  refine ⟨by simpa [enabled, Rule.alts, group] using hen, ?_⟩
  obtain ⟨⟨left, ty, right, operand⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp h
  obtain ⟨_, _, _, hl, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  obtain ⟨q, first, _, hty, hr, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp ht)
  obtain ⟨_, _, last, hc, ho, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨hscan, hg, rfl, rfl⟩ := typeArgumentClose_hit hc
  refine ⟨left, ty, q, first, right, operand, last, hs, hk, hty, hscan, hg, ?_, rfl, rfl⟩
  rw [Doc.eval] at ho
  split at ho
  · rw [missingExpression_result] at ho
    split at ho <;> contradiction
  · exact ho

theorem typeAssertion_power {next : Token}
    (hit : Read.run grammar src (d + 1) .type_assertion ctx pos = .hit value stop tr)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok next) (hk : next.kind = .power) :
    Read.run grammar src (d + 3) .exponentiation_expression ctx pos =
      .fail (.syntaxError value.span.start) := by
  obtain ⟨mode, first, _, _, _, _, _, _, hs, hl, _, _, _, _, hv, _⟩ := typeAssertion_hit hit
  have ha : Read.run grammar src (d + 1) .await_expression ctx pos = .fail .miss := by
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos awaitExpression = _
    rw [awaitExpression, Doc.eval_tag, ite_eq_left (by rfl)]
    simp [Doc.eval_mapWithContext, Doc.eval, awaitHead, tok, hs, hl, markReply]
  have hu : Read.run grammar src (d + 2) .unary_expression ctx pos = .hit value stop
      { tr with marks := ⟨.unary_expression, "assertion", pos, stop⟩ :: tr.marks } := by
    change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos unaryExpression = _
    simp only [unaryExpression, unaryPrefixes, List.foldr_cons, List.foldr_nil]
    repeat
      erw [Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, hs]
      simp only [hl, reduceCtorEq, false_and, ite_false, markReply]
    erw [Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, ha]
    simp only [markReply]
    erw [Doc.eval, Doc.eval_tag, Doc.eval_ref, hit]
    simp [enabled, Rule.alts, group, mode, markReply]
  have he := exponentiation_error hs (by rw [hl, mode]; rfl) hu hn hk
  rw [hv]
  exact he

end Spec.TypeScript.Full
