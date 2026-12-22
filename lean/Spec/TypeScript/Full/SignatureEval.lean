import Spec.TypeScript.Full.FunctionTypeEval
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
  {tr : Derivation} {value : Node}

theorem memberParameters_hit {args : Delimited}
    (hit : eval src call ctx pos (memberParameters (r := r)) = .hit args stop tr) :
    ∃ left, scan src pos .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) pos = .hit args stop tr := by
  obtain ⟨⟨left, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hl, ha, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := signatureDelimiter_hit hl
  exact ⟨left, hs, hk, ha⟩

theorem memberResult_hit {result : Option Node} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (memberResult (r := r)) = .hit result stop tr) :
    ∃ t, scan src pos .normal ctx.mode = .ok t ∧ t.kind ≠ .arrow ∧
      optReply pos (call .signature_return ctx pos) = .hit result stop tr := by
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, hr, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨ht, valid⟩ := eval_validate_hit.mp hv
  obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp ht
  rw [eval_opt, eval_ref] at hr
  refine ⟨t, hs, ?_, hr⟩
  intro hk
  simp [strict, hk] at valid

theorem checkedStop_hit {p : Nat} {ending : Body r Terminator} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (checkedStop ending) = .hit p stop tr) :
    p = stop ∧ ∃ term, eval src call ctx pos ending = .hit term stop tr := by
  obtain ⟨⟨⟨t, term⟩, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, he, rfl⟩ := eval_seq_hit.mp hp
  rw [eval_here] at he
  cases he
  obtain ⟨hs, valid⟩ := eval_validate_hit.mp hv
  obtain ⟨_, _, _, ht, ho, rfl⟩ := eval_seq_hit.mp hs
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp ht
  cases term with
  | none => simp [strict] at valid
  | some x =>
    rw [eval_opt_some] at ho
    exact ⟨rfl, x, by simpa [Derivation.append] using ho⟩

theorem memberStop_hit {p : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (memberStop (r := r)) = .hit p stop tr) :
    p = stop ∧ ∃ ending, call .type_member_terminator ctx pos = .hit ending stop tr := by
  rw [memberStop] at hit
  obtain ⟨eq, ending, h⟩ := checkedStop_hit strict hit
  exact ⟨eq, ending, h⟩

theorem signatureTail_hit {types : Option Delimited} {args : Delimited} {result : Option Node}
    {p : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (signatureTail (r := r)) = .hit (types, args, result, p) stop tr) :
    p = stop ∧ ∃ ending left next q s u ts params ret last,
      optReply pos (call .type_parameters ctx pos) = .hit types q ts ∧
      scan src q .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) q = .hit args s params ∧
      scan src s .normal ctx.mode = .ok next ∧ next.kind ≠ .arrow ∧
      optReply s (call .signature_return ctx s) = .hit result u ret ∧
      call .type_member_terminator ctx u = .hit ending stop last ∧
      tr = ts.append (params.append (ret.append last)) := by
  obtain ⟨q, ts, _, ht, ha, rfl⟩ := eval_seq_hit.mp hit
  rw [eval_opt, eval_ref] at ht
  obtain ⟨s, params, _, hargs, hr, rfl⟩ := eval_seq_hit.mp ha
  obtain ⟨left, hs, hk, hparams⟩ := memberParameters_hit hargs
  obtain ⟨u, ret, last, hres, he, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨next, hn, ne, hret⟩ := memberResult_hit strict hres
  obtain ⟨eq, ending, hlast⟩ := memberStop_hit strict he
  exact ⟨eq, ending, left, next, q, s, u, ts, params, ret, last,
    ht, hs, hk, hparams, hn, ne, hret, hlast, rfl⟩

theorem signaturePart_hit {label : Alternative .call_signature}
    {head : Body .call_signature (Option Token)} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (signaturePart label head) = .hit value stop tr) :
    ∃ kw types args result ending left next p q s u front ts params ret last,
      eval src call ctx pos head = .hit kw p front ∧
      optReply p (call .type_parameters ctx p) = .hit types q ts ∧
      scan src q .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) q = .hit args s params ∧
      scan src s .normal ctx.mode = .ok next ∧ next.kind ≠ .arrow ∧
      optReply s (call .signature_return ctx s) = .hit result u ret ∧
      call .type_member_terminator ctx u = .hit ending stop last ∧
      value = Node.signature ctx kw types args result stop ∧
      value.span = ⟨(kw.map (·.span.start)).getD (types.getD args).span.start, stop⟩ ∧
      value.flags = .ofContext ctx ∧
      tr = ⟨front.tokens ++ ts.tokens ++ params.tokens ++ ret.tokens ++ last.tokens,
        ⟨.call_signature, label.val, pos, stop⟩ ::
          (front.marks ++ ts.marks ++ params.marks ++ ret.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, types, args, result, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨p, front, _, hh, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨rfl, ending, left, next, q, s, u, ts, params, ret, last,
    ht, hs, hk, hparams, hn, ne, hret, hlast, rfl⟩ := signatureTail_hit strict (eval_cut_hit.mp hc)
  exact ⟨kw, types, args, result, ending, left, next, p, q, s, u, front, ts, params, ret, last,
    hh, ht, hs, hk, hparams, hn, ne, hret, hlast, rfl, by cases kw <;> rfl,
    by cases kw <;> rfl, by simp [Derivation.append]⟩

theorem callSignature_hit (hit : eval src call ctx pos callSignature = .hit value stop tr) :
    eval src call ctx pos (signaturePart ⟨"call", by decide⟩ callStart) = .hit value stop tr ∨
    (eval src call ctx pos (signaturePart ⟨"call", by decide⟩ callStart) = .fail .miss ∧
      eval src call ctx pos (signaturePart ⟨"construct", by decide⟩ constructStart) =
        .hit value stop tr) := by
  rw [callSignature, eval] at hit
  split at hit
  next miss => exact .inr ⟨miss, hit⟩
  · exact .inl hit

end Spec.TypeScript.Full
