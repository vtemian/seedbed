import Spec.TypeScript.Full.Rules.ClassField
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {node : Node}

theorem fieldInitializer_flags (outer : Context) :
    (outer.enter .fieldInitializer).flags =
      { outer.flags with yieldContext := false, awaitContext := false, allowIn := true } := rfl

theorem fieldMarkers_exclusive {question bang : Option Node}
    (hit : eval src call ctx pos fieldMarkers = .hit (question, bang) stop tr) :
    question = none ∨ bang = none := by
  cases bang with
  | none => exact .inr rfl
  | some b =>
    obtain ⟨_, _, _, _, allowed, _, _⟩ := eval_suffix_some.mp hit
    cases question with
    | none => exact .inl rfl
    | some => cases allowed

theorem propertyDeclaration_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos propertyDeclaration = .hit node stop tr) :
    ∃ name question bang ty init term p q s u first markers types value last,
      call .property_name ctx pos = .hit name p first ∧
      eval src call ctx p fieldMarkers = .hit (question, bang) q markers ∧
      (question = none ∨ bang = none) ∧
      optReply q (call .annotation ctx q) = .hit ty s types ∧
      optReply s (call .initializer (ctx.enter .fieldInitializer) s) = .hit init u value ∧
      call .terminator ctx u = .hit term stop last ∧
      node = Node.inContext ctx ⟨name.span.start, stop⟩ .propertyDeclaration
        (.optionalMany none (.child name (.optional question (.optional bang
          (.optional ty (.optional init .nil)))))) ∧
      tr.marks = ⟨.property_declaration, "field", pos, stop⟩ ::
        (first.marks ++ markers.marks ++ types.marks ++ value.marks ++ last.marks) := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨⟨name, ⟨question, bang⟩, ty, init, next⟩, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, last, head, he, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨p, first, _, hn, hr, rfl⟩ := eval_seq_hit.mp (eval_validate_hit.mp head).1
  obtain ⟨q, markers, _, hq, ht, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨s, types, _, ha, hi, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨u, value, _, hv, look, rfl⟩ := eval_seq_hit.mp hi
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp look
  rw [eval_opt, eval_ref] at ha
  rw [eval_opt, eval_within, eval_ref] at hv
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit strict he
  exact ⟨name, question, bang, ty, init, term, p, q, s, u, first, markers, types, value,
    last, hn, hq, fieldMarkers_exclusive hq, ha, hv, ending, rfl, by simp [Derivation.append]⟩

theorem autoAccessor_hit (hit : eval src call ctx pos autoAccessor = .hit node stop tr) :
    ∃ inner, call .property_declaration ctx pos = .hit node stop inner ∧
      tr = { inner with marks := ⟨.auto_accessor, "accessor", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, inner, hf, rfl⟩ := eval_tag_hit.mp hit
  exact ⟨inner, hf, rfl⟩

end Spec.TypeScript.Full
