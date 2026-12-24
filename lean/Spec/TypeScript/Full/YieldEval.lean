import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t next : Token}

private theorem yieldExpression_fallback (h : Doc.eval src.entry src.bytes call ctx pos yieldInline = .fail .miss) :
    Doc.eval src.entry src.bytes call ctx pos yieldExpression = Doc.eval src.entry src.bytes call ctx pos yieldBare := by
  simp only [yieldExpression, Doc.eval_choice, yieldDelegate, yieldValue, Doc.eval_tag,
    Doc.eval_mapWithContext, Doc.eval_seq, h]
  rfl

theorem yieldExpression_lineBreak (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .kwYield) (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next)
    (hg : ctx.flags.yieldContext = true) (hb : next.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos yieldExpression =
      .hit (Node.inContext ctx t.span .yieldExpression (.optional none (.optional none .nil)))
        t.span.stop ⟨[t], [⟨.yield_expression, "bare", pos, t.span.stop⟩]⟩ := by
  have hh : Doc.eval src.entry src.bytes call ctx pos yieldHead = .hit (t, next) t.span.stop { tokens := [t] } := by
    simp [yieldHead, tok, Doc.eval, hs, hk, hn, hg, Derivation.append]
  have hi : Doc.eval src.entry src.bytes call ctx pos yieldInline = .fail .miss := by
    rw [yieldInline, Doc.eval, hh]
    simp [hb]
  rw [yieldExpression_fallback hi, yieldBare, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, hh]
  rfl

theorem yieldExpression_miss (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .kwYield) (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next)
    (hg : ctx.flags.yieldContext = false) (ho : sameLineOperand next = false) :
    Doc.eval src.entry src.bytes call ctx pos yieldExpression = .fail .miss := by
  have hh : Doc.eval src.entry src.bytes call ctx pos yieldHead = .fail .miss := by
    simp [yieldHead, tok, Doc.eval, hs, hk, hn, hg, ho]
  have hi : Doc.eval src.entry src.bytes call ctx pos yieldInline = .fail .miss := by rw [yieldInline, Doc.eval, hh]
  rw [yieldExpression_fallback hi, yieldBare, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, hh]
  rfl

theorem yieldExpression_star_miss (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .kwYield) (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next)
    (hg : ctx.flags.yieldContext = false) (ho : next.kind = .star) :
    Doc.eval src.entry src.bytes call ctx pos yieldExpression = .fail .miss := by
  apply yieldExpression_miss hs hk hn hg
  rw [sameLineOperand, ho]
  cases next.precedingLineBreak <;> decide +kernel

end Spec.TypeScript.Full
