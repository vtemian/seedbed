import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FunctionTypeEval
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
  {tr : Derivation} {value : Node}

theorem memberParameters_hit {src : Read.Input} {args : Delimited}
    (hit : Doc.eval src.entry src.bytes call ctx pos (memberParameters (r := r)) = .hit args stop tr) :
    ∃ left, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) pos = .hit args stop tr := by
  obtain ⟨⟨left, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hl, ha, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := signatureDelimiter_hit hl
  exact ⟨left, hs, hk, ha⟩

theorem memberResult_hit {src : Read.Input} {result : Option Node} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (memberResult (r := r)) = .hit result stop tr) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind ≠ .arrow ∧
      optReply pos (call .signature_return ctx pos) = .hit result stop tr := by
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨ht, valid⟩ := Doc.eval_validate_hit.mp hv
  obtain ⟨hs, rfl, rfl⟩ := Doc.peek_hit_iff.mp ht
  rw [Doc.eval_opt, Doc.eval_ref] at hr
  refine ⟨t, hs, ?_, hr⟩
  intro hk
  simp [strict, hk] at valid

theorem checkedStop_hit {src : Read.Input} {p : Nat} {ending : Body r Terminator} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (checkedStop ending) = .hit p stop tr) :
    p = stop ∧ ∃ term, Doc.eval src.entry src.bytes call ctx pos ending = .hit term stop tr := by
  obtain ⟨⟨⟨t, term⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, he, rfl⟩ := Doc.eval_seq_hit.mp hp
  rw [Doc.eval_here] at he
  cases he
  obtain ⟨hs, valid⟩ := Doc.eval_validate_hit.mp hv
  obtain ⟨_, _, _, ht, ho, rfl⟩ := Doc.eval_seq_hit.mp hs
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp ht
  cases term with
  | none => simp [strict] at valid
  | some x =>
    rw [Doc.eval_opt_some] at ho
    exact ⟨rfl, x, by simpa [Derivation.append] using ho⟩

theorem memberStop_hit {src : Read.Input} {p : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (memberStop (r := r)) = .hit p stop tr) :
    p = stop ∧ ∃ ending, call .type_member_terminator ctx pos = .hit ending stop tr := by
  rw [memberStop] at hit
  obtain ⟨eq, ending, h⟩ := checkedStop_hit strict hit
  exact ⟨eq, ending, h⟩

theorem signatureTail_hit {src : Read.Input} {types : Option Delimited} {args : Delimited} {result : Option Node}
    {p : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (signatureTail (r := r)) = .hit (types, args, result, p) stop tr) :
    p = stop ∧ ∃ ending left next q s u ts params ret last,
      optReply pos (call .type_parameters ctx pos) = .hit types q ts ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) q = .hit args s params ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes s .normal = .ok next ∧ next.kind ≠ .arrow ∧
      optReply s (call .signature_return ctx s) = .hit result u ret ∧
      call .type_member_terminator ctx u = .hit ending stop last ∧
      tr = ts.append (params.append (ret.append last)) := by
  obtain ⟨q, ts, _, ht, ha, rfl⟩ := Doc.eval_seq_hit.mp hit
  rw [Doc.eval_opt, Doc.eval_ref] at ht
  obtain ⟨s, params, _, hargs, hr, rfl⟩ := Doc.eval_seq_hit.mp ha
  obtain ⟨left, hs, hk, hparams⟩ := memberParameters_hit hargs
  obtain ⟨u, ret, last, hres, he, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨next, hn, ne, hret⟩ := memberResult_hit strict hres
  obtain ⟨eq, ending, hlast⟩ := memberStop_hit strict he
  exact ⟨eq, ending, left, next, q, s, u, ts, params, ret, last,
    ht, hs, hk, hparams, hn, ne, hret, hlast, rfl⟩

theorem signaturePart_hit {src : Read.Input} {label : Alternative .call_signature}
    {head : Body .call_signature (Option Token)} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (signaturePart label head) = .hit value stop tr) :
    ∃ kw types args result ending left next p q s u front ts params ret last,
      Doc.eval src.entry src.bytes call ctx pos head = .hit kw p front ∧
      optReply p (call .type_parameters ctx p) = .hit types q ts ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) q = .hit args s params ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes s .normal = .ok next ∧ next.kind ≠ .arrow ∧
      optReply s (call .signature_return ctx s) = .hit result u ret ∧
      call .type_member_terminator ctx u = .hit ending stop last ∧
      value = Node.signature ctx kw types args result stop ∧
      value.span = ⟨(kw.map (·.span.start)).getD (types.getD args).span.start, stop⟩ ∧
      value.flags = .ofContext ctx ∧
      tr = ⟨front.tokens ++ ts.tokens ++ params.tokens ++ ret.tokens ++ last.tokens,
        ⟨.call_signature, label.val, pos, stop⟩ ::
          (front.marks ++ ts.marks ++ params.marks ++ ret.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨kw, types, args, result, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨p, front, _, hh, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨rfl, ending, left, next, q, s, u, ts, params, ret, last,
    ht, hs, hk, hparams, hn, ne, hret, hlast, rfl⟩ := signatureTail_hit strict (Doc.eval_cut_hit.mp hc)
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
