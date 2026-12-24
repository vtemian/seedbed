import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Rules.ClassField
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {node : Node}

theorem fieldInitializer_flags (outer : Context) :
    (outer.enter .fieldInitializer).flags =
      { outer.flags with yieldContext := false, awaitContext := false, allowIn := true } := rfl

theorem fieldMarkers_exclusive {question bang : Option Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos fieldMarkers = .hit (question, bang) stop tr) :
    question = none ∨ bang = none := by
  cases bang with
  | none => exact .inr rfl
  | some b =>
    obtain ⟨_, _, _, _, allowed, _, _⟩ := Doc.eval_suffix_some.mp hit
    cases question with
    | none => exact .inl rfl
    | some => cases allowed

theorem propertyDeclaration_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos propertyDeclaration = .hit node stop tr) :
    ∃ name question bang ty init term p q s u first markers types value last,
      call .property_name ctx pos = .hit name p first ∧
      Doc.eval src.entry src.bytes call ctx p fieldMarkers = .hit (question, bang) q markers ∧
      (question = none ∨ bang = none) ∧
      optReply q (call .annotation ctx q) = .hit ty s types ∧
      optReply s (call .initializer (ctx.enter .fieldInitializer) s) = .hit init u value ∧
      call .terminator ctx u = .hit term stop last ∧
      node = Node.inContext ctx ⟨name.span.start, stop⟩ .propertyDeclaration
        (.optionalMany none (.child name (.optional question (.optional bang
          (.optional ty (.optional init .nil)))))) ∧
      tr.marks = ⟨.property_declaration, "field", pos, stop⟩ ::
        (first.marks ++ markers.marks ++ types.marks ++ value.marks ++ last.marks) := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨⟨name, ⟨question, bang⟩, ty, init, next⟩, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨u, _, last, head, he, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨p, first, _, hn, hr, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_validate_hit.mp head).1
  obtain ⟨q, markers, _, hq, ht, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨s, types, _, ha, hi, rfl⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨_, value, _, hv, look, rfl⟩ := Doc.eval_seq_hit.mp hi
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp look
  rw [Doc.eval_opt, Doc.eval_ref] at ha
  rw [Doc.eval_opt, Doc.eval_within, Doc.eval_ref] at hv
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit strict he
  exact ⟨name, question, bang, ty, init, term, p, q, s, u, first, markers, types, value,
    last, hn, hq, fieldMarkers_exclusive hq, ha, hv, ending, rfl, by simp [Derivation.append]⟩

theorem autoAccessor_hit (hit : Doc.eval src.entry src.bytes call ctx pos autoAccessor = .hit node stop tr) :
    ∃ inner, call .property_declaration ctx pos = .hit node stop inner ∧
      tr = { inner with marks := ⟨.auto_accessor, "accessor", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, inner, hf, rfl⟩ := Doc.eval_tag_hit.mp hit
  exact ⟨inner, hf, rfl⟩

end Spec.TypeScript.Full
