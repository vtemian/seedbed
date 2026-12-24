import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeOperatorEval
import Spec.TypeScript.Full.SignatureReturnEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node} {r : Rule}

theorem signatureDelimiter_hit {kind : TokenKind} {t : Token}
    (hit : Doc.eval src.entry src.bytes call ctx pos (signatureDelimiter (r := r) kind) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = kind ∧ stop = pos ∧ tr = {} := by
  obtain ⟨h, check⟩ := Doc.eval_validate_hit.mp hit
  obtain ⟨hs, rfl, rfl⟩ := Doc.peek_hit_iff.mp h
  exact ⟨hs, by simpa using check, rfl, rfl⟩

theorem missingParameters_result {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (missingParameters (r := r)) =
      if ctx.flags.typeProbe && t.kind != .leftParen then
        .hit ⟨⟨pos, pos⟩, ⟨⟨pos, pos⟩, [], false⟩⟩ pos {}
      else .fail .miss := by
  cases hp : ctx.flags.typeProbe <;> by_cases hk : t.kind = .leftParen <;>
    simp [missingParameters, Doc.eval, hp, hs, hk, Derivation.append]

theorem callableParameters_strict (strict : ctx.flags.typeProbe = false) (afterPrefix : Bool)
    (args : Body r Delimited) :
    Doc.eval src.entry src.bytes call ctx pos (if afterPrefix then .choice missingParameters args else args) =
      Doc.eval src.entry src.bytes call ctx pos args := by
  cases afterPrefix <;> simp [missingParameters, Doc.eval, strict]

theorem callableResult_strict (strict : ctx.flags.typeProbe = false) (result : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (.choice probeCallableResult result) = Doc.eval src.entry src.bytes call ctx pos result := by
  simp [probeCallableResult, Doc.eval, strict]

theorem callableResult_probe (probe : ctx.flags.typeProbe = true) (result : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (.choice probeCallableResult result) =
      cutReply pos (Doc.eval src.entry src.bytes call ctx pos (callableTarget (r := r))) := by
  rw [Doc.eval_choice, probeCallableResult, Doc.eval_map, Doc.eval_seq]
  simp only [Doc.eval_cut]
  cases h : Doc.eval src.entry src.bytes call ctx pos (callableTarget (r := r)) with
  | fail reason => cases reason <;> simp [Doc.eval, probe, h, cutReply, bindReply, choiceReply]
  | hit => simp [Doc.eval, probe, h, cutReply, bindReply, choiceReply, Derivation.append]

theorem callableTail_hit {parameters : Delimited} {afterPrefix : Bool} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (callableTail (r := r) afterPrefix) = .hit (parameters, value) stop tr) :
    ∃ left q arrow first last,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) pos = .hit parameters q first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok arrow ∧ arrow.kind = .arrow ∧
      call .signature_return ctx q = .hit value stop last ∧
      Doc.eval src.entry src.bytes call ctx q (returnAfter (r := r) .arrow) = .hit value stop last ∧
      tr = first.append last := by
  unfold callableTail at hit
  obtain ⟨q, _, _, ha, hr, rfl⟩ := Doc.eval_seq_hit.mp hit
  rw [callableParameters_strict (src := src) strict] at ha
  rw [callableResult_strict (src := src) strict] at hr
  obtain ⟨⟨left, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp ha
  obtain ⟨_, _, first, hl, hf, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := signatureDelimiter_hit (src := src) hl
  obtain ⟨⟨arrow, _⟩, ht, rfl⟩ := Doc.eval_map_hit.mp hr
  obtain ⟨_, _, last, hu, hc, rfl⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨hn, he, rfl, rfl⟩ := signatureDelimiter_hit (src := src) hu
  exact ⟨left, _, arrow, first, last, hs, hk, hf, hn, he, hc,
    (returnAfter_hit (src := src)).mpr ⟨⟨arrow, hn, he⟩, hc⟩, rfl⟩

theorem constructorType_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos constructorType = .hit value stop tr) :
    ∃ m : Option Token, ∃ kw types parameters result q first last,
      (∀ t ∈ m, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwAbstract ∧ t.flags = .plain) ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes ((m.map (·.span.stop)).getD pos) .normal = .ok kw ∧
      kw.kind = .kwNew ∧ kw.flags = .plain ∧
      optReply kw.span.stop (call .type_parameters ctx kw.span.stop) = .hit types q first ∧
      Doc.eval src.entry src.bytes call ctx q (callableTail (r := .constructor_type) true) =
        .hit (parameters, result) stop last ∧
      value = Node.constructorType ctx pos m kw types parameters result ∧ value.flags = .ofContext ctx ∧
      tr = ⟨m.toList ++ kw :: (first.tokens ++ last.tokens),
        ⟨.constructor_type, if m.isSome then "abstract" else "new", pos, stop⟩ ::
          (first.marks ++ last.marks)⟩ := by
  have parts : ∃ label modifier,
      Doc.eval src.entry src.bytes call ctx pos (constructorPart label modifier) = .hit value stop tr ∧
      ∀ m p front, Doc.eval src.entry src.bytes call ctx pos modifier = .hit m p front →
        (∀ t ∈ m, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwAbstract ∧ t.flags = .plain) ∧
        p = (m.map (·.span.stop)).getD pos ∧ front = { tokens := m.toList } ∧
        label.val = (if m.isSome then "abstract" else "new") := by
    rw [constructorType, Doc.eval] at hit
    split at hit
    · refine ⟨_, _, hit, ?_⟩
      intro m p front h
      obtain ⟨⟨⟨⟩, t⟩, hp, rfl⟩ := Doc.eval_map_hit.mp h
      obtain ⟨_, _, _, hl, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
      rw [Doc.eval] at hl
      split at hl <;> try contradiction
      cases hl
      obtain ⟨hs, hk, he, rfl, rfl⟩ := typeKeyword_hit (src := src) strict ht
      exact ⟨by simpa using And.intro hs (And.intro hk he), rfl, rfl, rfl⟩
    · refine ⟨_, _, hit, ?_⟩
      intro m p front h
      rw [Doc.eval, Doc.eval_here] at h
      cases h
      exact ⟨by simp, rfl, rfl, rfl⟩
  obtain ⟨label, modifier, h, spec⟩ := parts
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp h
  obtain ⟨⟨_, m, kw, types, params, result⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hh, hrest, rfl⟩ := Doc.eval_seq_hit.mp hp
  rw [Doc.eval_here] at hh
  cases hh
  obtain ⟨_, _, _, hmod, hk, rfl⟩ := Doc.eval_seq_hit.mp hrest
  obtain ⟨modspec, rfl, rfl, hlabel⟩ := spec _ _ _ hmod
  obtain ⟨_, _, _, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hk
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit (src := src) strict ht
  obtain ⟨q, first, last, ho, tail, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  rw [Doc.eval_opt, Doc.eval_ref] at ho
  exact ⟨m, kw, types, params, result, q, first, last, modspec, hs, kind, plain, ho, tail,
    rfl, rfl, by simp [Derivation.append, hlabel]⟩

end Spec.TypeScript.Full
