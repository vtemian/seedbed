import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem accessorStop_hit {p : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos accessorStop = .hit p stop tr) :
    p = stop ∧ ∃ t ending, scan src pos .normal ctx.mode = .ok t ∧ t.kind ≠ .leftBrace ∧
      call .type_member_terminator ctx pos = .hit ending stop tr := by
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, he, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨ht, valid⟩ := eval_validate_hit.mp hv
  obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp ht
  obtain ⟨eq, ending, hlast⟩ := memberStop_hit strict he
  refine ⟨eq, t, ending, hs, ?_, hlast⟩
  intro hk
  simp [hk] at valid

theorem accessorResult_hit {ty : Option Node}
    (hit : eval src call ctx pos (opt (r := .accessor_signature) (returnAfter .colon)) =
      .hit ty stop tr) :
    ∃ t, scan src pos .normal ctx.mode = .ok t ∧
      optReply pos (if t.kind = .colon then call .signature_return ctx pos else .fail .miss) =
        .hit ty stop tr := by
  rw [eval_opt, returnAfter_result] at hit
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [hs, optReply] at hit
  | ok t => exact ⟨t, rfl, by simpa only [hs] using hit⟩

theorem accessorPart_hit {label : Alternative .accessor_signature} {getter : Bool} {value : Node}
    (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (accessorPart label getter) = .hit value stop tr) :
    ∃ kw name types args ty left next afterResult ending p q s u v front key ts params ret last,
      eval src call ctx pos (accessorKeyword getter) = .hit kw p front ∧
      call .property_name ctx p = .hit name q key ∧
      optReply q (call .type_parameters ctx q) = .hit types s ts ∧
      scan src s .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) s = .hit args u params ∧
      scan src u .normal ctx.mode = .ok next ∧
      optReply u (if next.kind = .colon then call .signature_return ctx u else .fail .miss) =
        .hit ty v ret ∧
      scan src v .normal ctx.mode = .ok afterResult ∧ afterResult.kind ≠ .leftBrace ∧
      call .type_member_terminator ctx v = .hit ending stop last ∧
      value = Node.accessor ctx getter kw name types args ty stop ∧
      value.span = ⟨kw.span.start, stop⟩ ∧ value.flags = .ofContext ctx ∧
      tr = ⟨front.tokens ++ key.tokens ++ ts.tokens ++ params.tokens ++ ret.tokens ++ last.tokens,
        ⟨.accessor_signature, label.val, pos, stop⟩ ::
          (front.marks ++ key.marks ++ ts.marks ++ params.marks ++ ret.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, name, types, args, ty, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨p, front, _, hk, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨q, key, _, hn, ht, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp hc)
  obtain ⟨s, ts, _, htypes, ha, rfl⟩ := eval_seq_hit.mp ht
  rw [eval_opt, eval_ref] at htypes
  obtain ⟨u, params, _, hargs, hr, rfl⟩ := eval_seq_hit.mp ha
  obtain ⟨left, hs, hl, hparams⟩ := memberParameters_hit hargs
  obtain ⟨v, ret, last, hres, he, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨next, hu, hret⟩ := accessorResult_hit hres
  obtain ⟨rfl, afterResult, ending, hv, ne, hlast⟩ := accessorStop_hit strict he
  exact ⟨kw, name, types, args, ty, left, next, afterResult, ending, p, q, s, u, v,
    front, key, ts, params, ret, last, hk, hn, htypes, hs, hl, hparams, hu, hret, hv, ne, hlast,
    rfl, by cases getter <;> rfl, by cases getter <;> rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
