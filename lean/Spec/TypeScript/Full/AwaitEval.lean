import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t next : Token} {tr : Derivation}

theorem awaitHead_hit :
    Doc.eval src.entry src.bytes call ctx pos awaitHead = .hit t stop tr ↔
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwAwait ∧
      (∃ following, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok following ∧
        (ctx.flags.awaitContext || sameLineOperand following) = true) ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  constructor
  · intro hit
    simp only [awaitHead, tok, Doc.eval] at hit
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [hs] at hit
    | ok u =>
      by_cases hk : u.kind = .kwAwait
      · cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes u.span.stop .normal with
        | error => simp [hs, hk, hn] at hit
        | ok v =>
          by_cases hg : (ctx.flags.awaitContext || sameLineOperand v) = true
          · simp [hs, hk, hn, hg, Derivation.append] at hit
            obtain ⟨rfl, rfl, rfl⟩ := hit
            exact ⟨rfl, hk, ⟨v, hn, hg⟩, rfl, rfl⟩
          · simp [hs, hk, hn, hg] at hit
      · simp [hs, hk] at hit
  · rintro ⟨hs, hk, ⟨v, hn, hg⟩, rfl, rfl⟩
    simp [awaitHead, tok, Doc.eval, hs, hk, hn, hg, Derivation.append]

theorem awaitHead_miss (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = .kwAwait)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next)
    (hg : (ctx.flags.awaitContext || sameLineOperand next) = false) :
    Doc.eval src.entry src.bytes call ctx pos awaitHead = .fail .miss := by
  simp [awaitHead, tok, Doc.eval, hs, hk, hn, hg]

theorem awaitExpression_miss (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = .kwAwait)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next)
    (hg : (ctx.flags.awaitContext || sameLineOperand next) = false) :
    Doc.eval src.entry src.bytes call ctx pos awaitExpression = .fail .miss := by
  rw [awaitExpression, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval,
    awaitHead_miss hs hk hn hg]
  rfl

theorem awaitExpression_hit {d : Nat} {value : Node}
    (hit : Read.run grammar src (d + 1) .await_expression ctx pos = .hit value stop tr) :
    ∃ t next operand rest, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwAwait ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next ∧
      (ctx.flags.awaitContext || sameLineOperand next) = true ∧
      Read.run grammar src d .unary_expression (ctx.enter (.jsx .unary)) t.span.stop = .hit operand stop rest ∧
      value = Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .awaitExpression (.child operand .nil) ∧
      tr = ⟨t :: rest.tokens, ⟨.await_expression, "operand", pos, stop⟩ :: rest.marks⟩ := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos awaitExpression = _ at hit
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, operand⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp h
  obtain ⟨_, _, rest, hh, hu, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, ⟨next, hn, hg⟩, rfl, rfl⟩ := awaitHead_hit.mp hh
  exact ⟨t, next, operand, rest, hs, hk, hn, hg, Doc.eval_cut_hit.mp hu, rfl, rfl⟩

end Spec.TypeScript.Full
