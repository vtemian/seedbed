import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SignatureEval
import Spec.TypeScript.Full.TerminatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {label : Alternative .variable_statement} {lead : Body .variable_statement Token}
  {value : Node} {tr : Derivation}

theorem variablePart_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (variablePart label lead) = .hit value stop tr) :
    ∃ decls q first last term,
      Doc.eval src.entry src.bytes call ctx pos (.look lead) = .hit () pos {} ∧
      call .declaration_list (ctx.enter .allowIn) pos = .hit decls q first ∧
      Doc.eval src.entry src.bytes call ctx q (checkedStop (r := .variable_statement) (.ref .terminator)) =
        .hit stop stop last ∧
      call .terminator ctx q = .hit term stop last ∧
      value = Node.inContext ctx ⟨decls.span.start, stop⟩ .variableStatement
        (.optionalMany none (.child decls .nil)) ∧
      tr = ⟨first.tokens ++ last.tokens,
        ⟨.variable_statement, label.val, pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨⟨⟩, decls, p⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨start, front, _, hl, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨rfl, rfl⟩ : start = pos ∧ front = {} := by
    rw [Doc.eval_look] at hl
    cases h : Doc.eval src.entry src.bytes call ctx pos lead with
    | fail => simp [h, lookReply] at hl
    | hit =>
      rw [h] at hl
      cases hl
      exact ⟨rfl, rfl⟩
  obtain ⟨q, first, last, hd, he, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit strict he
  exact ⟨decls, q, first, last, term, hl, hd, he, ending, rfl, by simp [Derivation.append]⟩

theorem variablePart_boundary {depth : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src depth) ctx pos (variablePart label lead) = .hit value stop tr) :
    ∃ decls q first last next,
      Read.run grammar src depth .declaration_list (ctx.enter .allowIn) pos = .hit decls q first ∧
      Doc.eval src.entry src.bytes (Read.run grammar src depth) ctx q (checkedStop (r := .variable_statement) (.ref .terminator)) =
        .hit stop stop last ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok next ∧
      ((next.kind = .semicolon ∧ stop = next.span.stop ∧ last.tokens = [next]) ∨
        (∃ reason, insertion .statement next = some reason ∧ stop = q ∧ last.tokens = [])) := by
  obtain ⟨decls, q, first, last, term, _, hd, he, ending, _⟩ := variablePart_hit strict hit
  change Read.runTermination src ctx q depth .statement = .hit term stop last at ending
  obtain ⟨next, hs, ht, hstop, _, htoks⟩ := termination_hit ending
  refine ⟨decls, q, first, last, next, hd, he, hs, ?_⟩
  cases term with
  | written s =>
    obtain ⟨hk, rfl⟩ := written_iff.mp ht
    exact .inl ⟨hk, hstop, htoks⟩
  | inserted p reason =>
    obtain ⟨rfl, hi⟩ := inserted_iff.mp ht
    exact .inr ⟨reason, hi, hstop, htoks⟩

end Spec.TypeScript.Full
