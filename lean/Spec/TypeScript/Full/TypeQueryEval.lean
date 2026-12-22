import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation} {t : Token}

theorem typeQueryArguments_result (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos typeQueryArguments =
      if !t.precedingLineBreak && t.kind == .less then
        markReply .type_query "arguments" pos (call .type_arguments ctx pos)
      else .fail .miss := by
  rw [typeQueryArguments, eval_tag, ite_eq_left (by rfl), eval, eval, peek_guard _ hs]
  by_cases ok : t.precedingLineBreak = false ∧ t.kind = .less <;>
    cases ha : call .type_arguments ctx pos <;> simp [ok, eval_ref, ha, markReply, Derivation.append]

theorem typeQueryArguments_miss (hs : scan src pos .normal ctx.mode = .ok t)
    (skip : t.precedingLineBreak = true ∨ t.kind = .leftShift) :
    eval src call ctx pos typeQueryArguments = .fail .miss := by
  rw [typeQueryArguments_result hs]
  rcases skip with hb | hk <;> simp [*]

theorem missingQueryName_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos missingQueryName = .fail .miss := by
  simp [missingQueryName, missingTypeAt, eval, strict]

theorem typeQueryHead_hit {name : Node} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos typeQueryHead = .hit (t, name) stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwTypeof ∧ t.flags = .plain ∧
      ∃ next inner, scan src t.span.stop .normal ctx.mode = .ok next ∧ next.kind ≠ .kwImport ∧
        call .entity_name ctx t.span.stop = .hit name stop inner ∧
        tr = ⟨t :: inner.tokens, ⟨.type_query, "name", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨_, _, _, hk, hm, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨hs, ht, he, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨⟨next, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, _, hg, hn, rfl⟩ := eval_seq_hit.mp hp
  simp only [eval_choice, missingQueryName_strict strict, choiceReply] at hn
  obtain ⟨⟨_, _⟩, ha, rfl⟩ := eval_map_hit.mp hn
  obtain ⟨_, _, inner, hv, hc, rfl⟩ := eval_seq_hit.mp ha
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp (eval_validate_hit.mp hv).1
  cases hs' : scan src t.span.stop .normal ctx.mode with
  | error => simp [eval, hs'] at hg
  | ok u =>
    rw [peek_guard _ hs'] at hg
    split at hg
    next ok =>
      cases hg
      exact ⟨hs, ht, he, next, inner, rfl, by simpa using ok, eval_cut_hit.mp hc, rfl⟩
    · contradiction

theorem typeQueryArguments_optional {args : Option Delimited}
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (opt typeQueryArguments) = .hit args stop tr ↔
      match args with
      | none => stop = pos ∧ tr = {} ∧ (t.precedingLineBreak = true ∨ t.kind ≠ .less ∨
          call .type_arguments ctx pos = .fail .miss)
      | some a => t.precedingLineBreak = false ∧ t.kind = .less ∧ ∃ inner,
          call .type_arguments ctx pos = .hit a stop inner ∧
          tr = { inner with marks := ⟨.type_query, "arguments", pos, stop⟩ :: inner.marks } := by
  cases args
  · rw [eval_opt_none, typeQueryArguments_result hs]
    split <;> cases call .type_arguments ctx pos <;> simp [markReply] <;> grind
  · rw [eval_opt_some, typeQueryArguments_result hs]
    split <;> cases call .type_arguments ctx pos <;> simp [markReply, and_assoc] <;> grind

theorem typeQuery_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos typeQuery = .hit value stop tr) :
    ∃ t name next q inner follow args tail,
      scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwTypeof ∧ t.flags = .plain ∧
      scan src t.span.stop .normal ctx.mode = .ok next ∧ next.kind ≠ .kwImport ∧
      call .entity_name ctx t.span.stop = .hit name q inner ∧
      scan src q .normal ctx.mode = .ok follow ∧
      eval src call ctx q (opt typeQueryArguments) = .hit args stop tail ∧
      value = Node.inContext ctx ⟨t.span.start, stop⟩ .typeQuery
        (.child name (.optionalMany (args.map Delimited.items) .nil)) ∧
      tr = Derivation.append ⟨t :: inner.tokens, ⟨.type_query, "name", pos, q⟩ :: inner.marks⟩ tail := by
  obtain ⟨⟨⟨t, name⟩, args, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, hh, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, he, next, inner, hn, hi, hc, rfl⟩ := typeQueryHead_hit strict hh
  obtain ⟨_, tail, _, ha, endPos, rfl⟩ := eval_seq_hit.mp ht
  rw [eval_here] at endPos
  cases endPos
  cases hf : scan src q .normal ctx.mode with
  | error =>
    rw [eval_opt, typeQueryArguments, eval_tag, ite_eq_left (by rfl)] at ha
    simp [eval, hf, optReply, markReply] at ha
  | ok follow =>
    exact ⟨t, name, next, q, inner, follow, args, tail, hs, hk, he, hn, hi, hc, hf, ha, rfl,
      by simp [Derivation.append]⟩

end Spec.TypeScript.Full
