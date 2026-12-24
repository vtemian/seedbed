import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Rules.FunctionBody
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
  {tr : Derivation} {kind : FunctionKind}

theorem functionBody_hit {node : Node}
    (hit : eval src call ctx pos functionBody = .hit node stop tr) :
    ∃ inner, call .block ctx pos = .hit node stop inner ∧
      tr = { inner with marks := ⟨.function_body, "block", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, inner, hb, rfl⟩ := eval_tag_hit.mp hit
  exact ⟨inner, hb, rfl⟩

theorem functionParameters_hit {src : Read.Input} {args : Delimited}
    (hit : Doc.eval src.entry src.bytes call ctx pos (functionParameters (r := r) kind) = .hit args stop tr) :
    ∃ left, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters kind)) pos = .hit args stop tr := by
  obtain ⟨⟨left, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hl, ha, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := signatureDelimiter_hit hl
  exact ⟨left, hs, hk, ha⟩

theorem functionEnd_hit {src : Read.Input} {body : Option Node} {p : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (functionEnd (r := r) kind) = .hit (body, p) stop tr) :
    (∃ n, call .function_body (ctx.enter (.functionBody kind)) pos = .hit n stop tr ∧
      body = some n ∧ p = n.span.stop) ∨
    (call .function_body (ctx.enter (.functionBody kind)) pos = .fail .miss ∧
      body = none ∧ p = stop ∧ ∃ term, call .terminator ctx pos = .hit term stop tr) := by
  rw [functionEnd, Doc.eval_choice, Doc.eval, Doc.eval_within, Doc.eval_ref] at hit
  cases h : call .function_body (ctx.enter (.functionBody kind)) pos with
  | hit n q inner =>
    rw [h] at hit
    cases hit
    exact .inl ⟨n, rfl, rfl, rfl⟩
  | fail reason =>
    cases reason <;> simp [h, choiceReply] at hit
    obtain ⟨q, he, eq⟩ := Doc.eval_map_hit.mp hit
    cases eq
    obtain ⟨rfl, term, ht⟩ := checkedStop_hit strict he
    exact .inr ⟨rfl, rfl, rfl, term, ht⟩

end Spec.TypeScript.Full
