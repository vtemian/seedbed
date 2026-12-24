import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.ExpressionEval
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos q : Nat}
  {first next : Token} {left : Node} {tr : Derivation}

theorem powerBase_error {src : Read.Input} (hf : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first)
    (ha : allowsPower ctx.mode first.kind = false)
    (hu : call .unary_expression ctx pos = .hit left q tr)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok next) (hk : next.kind = .power) :
    Doc.eval src.entry src.bytes call ctx pos powerBase = .fail (.syntaxError first.span.start) := by
  rw [powerBase, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval, hf, hu, hn, powerIssue, hk, ha]
  rfl

theorem exponentiation_error {src : Read.Input} (hf : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first)
    (ha : allowsPower ctx.mode first.kind = false)
    (hu : call .unary_expression ctx pos = .hit left q tr)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok next) (hk : next.kind = .power) :
    Doc.eval src.entry src.bytes call ctx pos exponentiationExpression = .fail (.syntaxError first.span.start) := by
  rw [exponentiationExpression, Doc.eval_mapWithContext, Doc.eval, powerBase_error hf ha hu hn hk]

theorem powerBase_allows (hf : scan src pos .normal ctx.mode = .ok first)
    (hit : eval src call ctx pos powerBase = .hit left q tr)
    (hn : scan src q .normal ctx.mode = .ok next) (hk : next.kind = .power) :
    allowsPower ctx.mode first.kind = true := by
  obtain ⟨_, _, h, _⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨a, _, b⟩, hp, _⟩ := eval_map_hit.mp h
  obtain ⟨hs, hi⟩ := eval_validate_hit.mp hp
  obtain ⟨_, _, _, h1, h2, _⟩ := eval_seq_hit.mp hs
  obtain ⟨_, _, _, _, h3, _⟩ := eval_seq_hit.mp h2
  obtain ⟨hs1, _, _⟩ := peek_hit_iff.mp h1
  obtain ⟨hs2, rfl, _⟩ := peek_hit_iff.mp h3
  rw [hf] at hs1
  rw [hn] at hs2
  cases hs1
  cases hs2
  simpa [powerIssue, hk] using hi

end Spec.TypeScript.Full
