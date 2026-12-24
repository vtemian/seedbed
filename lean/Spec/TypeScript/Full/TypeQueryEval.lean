import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation} {t : Token}

theorem typeQueryArguments_result (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos typeQueryArguments =
      if !t.precedingLineBreak && t.kind == .less then
        markReply .type_query "arguments" pos (call .type_arguments ctx pos)
      else .fail .miss := by
  rw [typeQueryArguments, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, Doc.peek_guard _ hs]
  by_cases ok : t.precedingLineBreak = false ∧ t.kind = .less <;>
    cases ha : call .type_arguments ctx pos <;> simp [ok, Doc.eval_ref, ha, markReply, Derivation.append]

theorem typeQueryArguments_miss (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (skip : t.precedingLineBreak = true ∨ t.kind = .leftShift) :
    Doc.eval src.entry src.bytes call ctx pos typeQueryArguments = .fail .miss := by
  rw [typeQueryArguments_result hs]
  rcases skip with hb | hk <;> simp [*]

theorem missingQueryName_strict (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos missingQueryName = .fail .miss := by
  simp [missingQueryName, missingTypeAt, Doc.eval, strict]

theorem typeQueryHead_hit {name : Node} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos typeQueryHead = .hit (t, name) stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwTypeof ∧ t.flags = .plain ∧
      ∃ next inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next ∧ next.kind ≠ .kwImport ∧
        call .entity_name ctx t.span.stop = .hit name stop inner ∧
        tr = ⟨t :: inner.tokens, ⟨.type_query, "name", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨_, _, _, hk, hm, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, ht, he, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨⟨next, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hg, hn, rfl⟩ := Doc.eval_seq_hit.mp hp
  simp only [Doc.eval_choice, missingQueryName_strict strict, choiceReply] at hn
  obtain ⟨⟨_, _⟩, ha, rfl⟩ := Doc.eval_map_hit.mp hn
  obtain ⟨_, _, inner, hv, hc, rfl⟩ := Doc.eval_seq_hit.mp ha
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hv).1
  cases hs' : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => simp [Doc.eval, hs'] at hg
  | ok u =>
    rw [Doc.peek_guard _ hs'] at hg
    split at hg
    next ok =>
      cases hg
      exact ⟨hs, ht, he, next, inner, rfl, by simpa using ok, Doc.eval_cut_hit.mp hc, rfl⟩
    · contradiction

theorem typeQueryArguments_optional {args : Option Delimited}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (opt typeQueryArguments) = .hit args stop tr ↔
      match args with
      | none => stop = pos ∧ tr = {} ∧ (t.precedingLineBreak = true ∨ t.kind ≠ .less ∨
          call .type_arguments ctx pos = .fail .miss)
      | some a => t.precedingLineBreak = false ∧ t.kind = .less ∧ ∃ inner,
          call .type_arguments ctx pos = .hit a stop inner ∧
          tr = { inner with marks := ⟨.type_query, "arguments", pos, stop⟩ :: inner.marks } := by
  cases args
  · rw [Doc.eval_opt_none, typeQueryArguments_result hs]
    split <;> cases call .type_arguments ctx pos <;> simp [markReply] <;> grind
  · rw [Doc.eval_opt_some, typeQueryArguments_result hs]
    split <;> cases call .type_arguments ctx pos <;> simp [markReply, and_assoc] <;> grind

theorem typeQuery_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos typeQuery = .hit value stop tr) :
    ∃ t name next q inner follow args tail,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwTypeof ∧ t.flags = .plain ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next ∧ next.kind ≠ .kwImport ∧
      call .entity_name ctx t.span.stop = .hit name q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok follow ∧
      Doc.eval src.entry src.bytes call ctx q (opt typeQueryArguments) = .hit args stop tail ∧
      value = Node.inContext ctx ⟨t.span.start, stop⟩ .typeQuery
        (.child name (.optionalMany (args.map Delimited.items) .nil)) ∧
      tr = Derivation.append ⟨t :: inner.tokens, ⟨.type_query, "name", pos, q⟩ :: inner.marks⟩ tail := by
  obtain ⟨⟨⟨t, name⟩, args, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, he, next, inner, hn, hi, hc, rfl⟩ := typeQueryHead_hit strict hh
  obtain ⟨_, tail, _, ha, endPos, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_here] at endPos
  cases endPos
  cases hf : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
  | error =>
    rw [Doc.eval_opt, typeQueryArguments, Doc.eval_tag, ite_eq_left (by rfl)] at ha
    simp [Doc.eval, hf, optReply, markReply] at ha
  | ok follow =>
    exact ⟨t, name, next, q, inner, follow, args, tail, hs, hk, he, hn, hi, hc, hf, ha, rfl,
      by simp [Derivation.append]⟩

end Spec.TypeScript.Full
