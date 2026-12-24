import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem accessorStop_hit {p : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos accessorStop = .hit p stop tr) :
    p = stop ∧ ∃ t ending, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind ≠ .leftBrace ∧
      call .type_member_terminator ctx pos = .hit ending stop tr := by
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, he, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨ht, valid⟩ := Doc.eval_validate_hit.mp hv
  obtain ⟨hs, rfl, rfl⟩ := Doc.peek_hit_iff.mp ht
  obtain ⟨eq, ending, hlast⟩ := memberStop_hit strict he
  refine ⟨eq, t, ending, hs, ?_, hlast⟩
  intro hk
  simp [hk] at valid

theorem accessorResult_hit {ty : Option Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos (opt (r := .accessor_signature) (returnAfter .colon)) =
      .hit ty stop tr) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
      optReply pos (if t.kind = .colon then call .signature_return ctx pos else .fail .miss) =
        .hit ty stop tr := by
  rw [Doc.eval_opt, returnAfter_result] at hit
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [hs, optReply] at hit
  | ok t => exact ⟨t, rfl, by simpa only [hs] using hit⟩

theorem accessorPart_hit {label : Alternative .accessor_signature} {getter : Bool} {value : Node}
    (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (accessorPart label getter) = .hit value stop tr) :
    ∃ kw name types args ty left next afterResult ending p q s u v front key ts params ret last,
      Doc.eval src.entry src.bytes call ctx pos (accessorKeyword getter) = .hit kw p front ∧
      call .property_name ctx p = .hit name q key ∧
      optReply q (call .type_parameters ctx q) = .hit types s ts ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes s .normal = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) s = .hit args u params ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes u .normal = .ok next ∧
      optReply u (if next.kind = .colon then call .signature_return ctx u else .fail .miss) =
        .hit ty v ret ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes v .normal = .ok afterResult ∧ afterResult.kind ≠ .leftBrace ∧
      call .type_member_terminator ctx v = .hit ending stop last ∧
      value = Node.accessor ctx getter kw name types args ty stop ∧
      value.span = ⟨kw.span.start, stop⟩ ∧ value.flags = .ofContext ctx ∧
      tr = ⟨front.tokens ++ key.tokens ++ ts.tokens ++ params.tokens ++ ret.tokens ++ last.tokens,
        ⟨.accessor_signature, label.val, pos, stop⟩ ::
          (front.marks ++ key.marks ++ ts.marks ++ params.marks ++ ret.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨kw, name, types, args, ty, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨p, front, _, hk, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨q, key, _, hn, ht, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨s, ts, _, htypes, ha, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_opt, Doc.eval_ref] at htypes
  obtain ⟨u, params, _, hargs, hr, rfl⟩ := Doc.eval_seq_hit.mp ha
  obtain ⟨left, hs, hl, hparams⟩ := memberParameters_hit hargs
  obtain ⟨v, ret, last, hres, he, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨next, hu, hret⟩ := accessorResult_hit hres
  obtain ⟨rfl, afterResult, ending, hv, ne, hlast⟩ := accessorStop_hit strict he
  exact ⟨kw, name, types, args, ty, left, next, afterResult, ending, p, q, s, u, v,
    front, key, ts, params, ret, last, hk, hn, htypes, hs, hl, hparams, hu, hret, hv, ne, hlast,
    rfl, by cases getter <;> rfl, by cases getter <;> rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
