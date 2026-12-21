import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t next : Token}

private theorem yieldExpression_fallback (h : eval src call ctx pos yieldInline = .fail .miss) :
    eval src call ctx pos yieldExpression = eval src call ctx pos yieldBare := by
  simp only [yieldExpression, eval_choice, yieldDelegate, yieldValue, eval_tag,
    eval_mapWithContext, eval_seq, h]
  rfl

theorem yieldExpression_lineBreak (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwYield) (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hg : ctx.flags.yieldContext = true) (hb : next.precedingLineBreak = true) :
    eval src call ctx pos yieldExpression =
      .hit (Node.inContext ctx t.span .yieldExpression (.optional none (.optional none .nil)))
        t.span.stop ⟨[t], [⟨.yield_expression, "bare", pos, t.span.stop⟩]⟩ := by
  have hh : eval src call ctx pos yieldHead = .hit (t, next) t.span.stop { tokens := [t] } := by
    simp [yieldHead, tok, eval, hs, hk, hn, hg, Derivation.append]
  have hi : eval src call ctx pos yieldInline = .fail .miss := by
    rw [yieldInline, eval, hh]
    simp [hb]
  rw [yieldExpression_fallback hi, yieldBare, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, hh]
  rfl

theorem yieldExpression_miss (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwYield) (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hg : ctx.flags.yieldContext = false) (ho : sameLineOperand next = false) :
    eval src call ctx pos yieldExpression = .fail .miss := by
  have hh : eval src call ctx pos yieldHead = .fail .miss := by
    simp [yieldHead, tok, eval, hs, hk, hn, hg, ho]
  have hi : eval src call ctx pos yieldInline = .fail .miss := by rw [yieldInline, eval, hh]
  rw [yieldExpression_fallback hi, yieldBare, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, hh]
  rfl

theorem yieldExpression_star_miss (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwYield) (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hg : ctx.flags.yieldContext = false) (ho : next.kind = .star) :
    eval src call ctx pos yieldExpression = .fail .miss := by
  apply yieldExpression_miss hs hk hn hg
  rw [sameLineOperand, ho]
  cases next.precedingLineBreak <;> decide +kernel

end Spec.TypeScript.Full
