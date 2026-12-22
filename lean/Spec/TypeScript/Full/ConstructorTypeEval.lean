import Spec.TypeScript.Full.TypeOperatorEval
import Spec.TypeScript.Full.SignatureReturnEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node} {r : Rule}

theorem signatureDelimiter_hit {kind : TokenKind} {t : Token}
    (hit : eval src call ctx pos (signatureDelimiter (r := r) kind) = .hit t stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = kind ∧ stop = pos ∧ tr = {} := by
  obtain ⟨h, check⟩ := eval_validate_hit.mp hit
  obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp h
  exact ⟨hs, by simpa using check, rfl, rfl⟩

theorem missingParameters_result {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (missingParameters (r := r)) =
      if ctx.flags.typeProbe && t.kind != .leftParen then
        .hit ⟨⟨pos, pos⟩, ⟨⟨pos, pos⟩, [], false⟩⟩ pos {}
      else .fail .miss := by
  cases hp : ctx.flags.typeProbe <;> by_cases hk : t.kind = .leftParen <;>
    simp [missingParameters, eval, hp, hs, hk, Derivation.append]

theorem callableParameters_strict (strict : ctx.flags.typeProbe = false) (afterPrefix : Bool)
    (args : Body r Delimited) :
    eval src call ctx pos (if afterPrefix then .choice missingParameters args else args) =
      eval src call ctx pos args := by
  cases afterPrefix <;> simp [missingParameters, eval, strict]

theorem callableResult_strict (strict : ctx.flags.typeProbe = false) (result : Body r Node) :
    eval src call ctx pos (.choice probeCallableResult result) = eval src call ctx pos result := by
  simp [probeCallableResult, eval, strict]

theorem callableResult_probe (probe : ctx.flags.typeProbe = true) (result : Body r Node) :
    eval src call ctx pos (.choice probeCallableResult result) =
      cutReply pos (eval src call ctx pos (callableTarget (r := r))) := by
  rw [eval_choice, probeCallableResult, eval_map, eval_seq]
  simp only [eval_cut]
  cases h : eval src call ctx pos (callableTarget (r := r)) with
  | fail reason => cases reason <;> simp [eval, probe, h, cutReply, bindReply, choiceReply]
  | hit => simp [eval, probe, h, cutReply, bindReply, choiceReply, Derivation.append]

theorem callableTail_hit {parameters : Delimited} {afterPrefix : Bool} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (callableTail (r := r) afterPrefix) = .hit (parameters, value) stop tr) :
    ∃ left q arrow first last,
      scan src pos .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) pos = .hit parameters q first ∧
      scan src q .normal ctx.mode = .ok arrow ∧ arrow.kind = .arrow ∧
      call .signature_return ctx q = .hit value stop last ∧
      eval src call ctx q (returnAfter (r := r) .arrow) = .hit value stop last ∧
      tr = first.append last := by
  unfold callableTail at hit
  obtain ⟨q, _, _, ha, hr, rfl⟩ := eval_seq_hit.mp hit
  rw [callableParameters_strict strict] at ha
  rw [callableResult_strict strict] at hr
  obtain ⟨⟨left, _⟩, hp, rfl⟩ := eval_map_hit.mp ha
  obtain ⟨_, _, first, hl, hf, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := signatureDelimiter_hit hl
  obtain ⟨⟨arrow, _⟩, ht, rfl⟩ := eval_map_hit.mp hr
  obtain ⟨_, _, last, hu, hc, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨hn, he, rfl, rfl⟩ := signatureDelimiter_hit hu
  exact ⟨left, _, arrow, first, last, hs, hk, hf, hn, he, hc,
    returnAfter_hit.mpr ⟨⟨arrow, hn, he⟩, hc⟩, rfl⟩

theorem constructorType_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos constructorType = .hit value stop tr) :
    ∃ m : Option Token, ∃ kw types parameters result q first last,
      (∀ t ∈ m, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwAbstract ∧ t.flags = .plain) ∧
      scan src ((m.map (·.span.stop)).getD pos) .normal ctx.mode = .ok kw ∧
      kw.kind = .kwNew ∧ kw.flags = .plain ∧
      optReply kw.span.stop (call .type_parameters ctx kw.span.stop) = .hit types q first ∧
      eval src call ctx q (callableTail (r := .constructor_type) true) =
        .hit (parameters, result) stop last ∧
      value = Node.constructorType ctx pos m kw types parameters result ∧ value.flags = .ofContext ctx ∧
      tr = ⟨m.toList ++ kw :: (first.tokens ++ last.tokens),
        ⟨.constructor_type, if m.isSome then "abstract" else "new", pos, stop⟩ ::
          (first.marks ++ last.marks)⟩ := by
  have parts : ∃ label modifier,
      eval src call ctx pos (constructorPart label modifier) = .hit value stop tr ∧
      ∀ m p front, eval src call ctx pos modifier = .hit m p front →
        (∀ t ∈ m, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwAbstract ∧ t.flags = .plain) ∧
        p = (m.map (·.span.stop)).getD pos ∧ front = { tokens := m.toList } ∧
        label.val = (if m.isSome then "abstract" else "new") := by
    rw [constructorType, eval] at hit
    split at hit
    · refine ⟨_, _, hit, ?_⟩
      intro m p front h
      obtain ⟨⟨⟨⟩, t⟩, hp, rfl⟩ := eval_map_hit.mp h
      obtain ⟨_, _, _, hl, ht, rfl⟩ := eval_seq_hit.mp hp
      rw [eval] at hl
      split at hl <;> try contradiction
      cases hl
      obtain ⟨hs, hk, he, rfl, rfl⟩ := typeKeyword_hit strict ht
      exact ⟨by simpa using And.intro hs (And.intro hk he), rfl, rfl, rfl⟩
    · refine ⟨_, _, hit, ?_⟩
      intro m p front h
      rw [eval, eval_here] at h
      cases h
      exact ⟨by simp, rfl, rfl, rfl⟩
  obtain ⟨label, modifier, h, spec⟩ := parts
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp h
  obtain ⟨⟨_, m, kw, types, params, result⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hh, hrest, rfl⟩ := eval_seq_hit.mp hp
  rw [eval_here] at hh
  cases hh
  obtain ⟨_, _, _, hmod, hk, rfl⟩ := eval_seq_hit.mp hrest
  obtain ⟨modspec, rfl, rfl, hlabel⟩ := spec _ _ _ hmod
  obtain ⟨_, _, _, ht, hc, rfl⟩ := eval_seq_hit.mp hk
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict ht
  obtain ⟨q, first, last, ho, tail, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp hc)
  rw [eval_opt, eval_ref] at ho
  exact ⟨m, kw, types, params, result, q, first, last, modspec, hs, kind, plain, ho, tail,
    rfl, rfl, by simp [Derivation.append, hlabel]⟩

end Spec.TypeScript.Full
