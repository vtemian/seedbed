import Spec.TypeScript.Full.TypeAssertionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {root : Node} {tr : Derivation} {first next : Token}

theorem jsxRoot_result {r : Rule} :
    eval (owner := r) src call ctx pos jsxRoot =
      choiceReply (call .jsx_fragment (ctx.enter (.jsx .expression)) pos)
        (call .jsx_element (ctx.enter (.jsx .expression)) pos) := by
  rw [jsxRoot, eval_within, eval_choice, eval_ref, eval_ref]

theorem jsxAngle_modes :
    (ctx.mode = .ts ∧ eval src call ctx pos jsxUpdate = .fail .miss ∧
      eval src call ctx pos unaryJsx = .fail .miss) ∨
    (ctx.mode = .tsx ∧ eval src call ctx pos typeAssertion = .fail .miss) := by
  cases h : ctx.mode with
  | ts =>
    left
    refine ⟨rfl, ?_, ?_⟩
    · rw [jsxUpdate, eval_tag]
      simp [enabled, Rule.alts, group, h]
    · rw [unaryJsx, eval_tag]
      simp [enabled, Rule.alts, group, h]
  | tsx => exact .inr ⟨rfl, typeAssertion_tsx h⟩

theorem jsxUpdate_declined (miss : eval src call ctx pos jsxAhead = .fail .miss) :
    eval src call ctx pos (.choice jsxUpdate updateOperand) = eval src call ctx pos updateOperand := by
  rw [eval_choice, jsxUpdate, eval_tag]
  split
  · rw [eval, eval, eval, miss]
    rfl
  · rfl

theorem jsxUpdate_decision (mode : ctx.mode = .tsx)
    (ahead : eval src call ctx pos jsxAhead = .hit () pos {})
    (hit : eval (owner := .update_expression) src call ctx pos jsxRoot = .hit root stop tr)
    (scanNext : scan src stop .normal ctx.mode = .ok next) :
    eval src call ctx pos jsxUpdate =
      if next.kind == .less then .fail (.syntaxError root.span.start)
      else .hit root stop { tr with marks := ⟨.update_expression, "jsx", pos, stop⟩ :: tr.marks } := by
  rw [jsxUpdate, eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, mode])]
  rw [eval, eval, eval, ahead]
  simp only [eval, hit, scanNext]
  cases next.kind == .less <;> simp [markReply, Derivation.append]

theorem unaryJsx_decision (mode : ctx.mode = .tsx)
    (start : scan src pos .normal ctx.mode = .ok first)
    (hit : eval (owner := .unary_expression) src call ctx pos jsxRoot = .hit root stop tr) :
    eval src call ctx pos unaryJsx =
      if ctx.flags.jsxEntry == .unary && first.kind == .less then
        .hit root stop { tr with marks := ⟨.unary_expression, "jsx", pos, stop⟩ :: tr.marks }
      else .fail .miss := by
  rw [unaryJsx, eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, mode])]
  simp only [eval, start]
  by_cases h : (ctx.flags.jsxEntry == .unary && first.kind == .less) = true
  · simp only [ite_eq_left h, hit]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

end Spec.TypeScript.Full
