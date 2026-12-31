import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.TypeReplayEval

namespace Spec.TypeScript.Full

open Initial

section
variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {v : Access}
  {tr : Derivation} {r : Rule}

theorem genericTag_hit :
    Doc.eval src.entry src.bytes call ctx pos (genericTag (r := r)) = .hit v stop tr ↔
      ∃ types q first tpl rest, call .type_arguments_in_expression ctx pos = .hit types q first ∧
        call .tagged_template ctx q = .hit tpl stop rest ∧ v = .genericTagged types.items tpl ∧
        tr = first.append rest := by
  constructor
  · intro h
    obtain ⟨⟨types, tpl⟩, pair, rfl⟩ := Doc.eval_map_hit.mp h
    obtain ⟨q, first, rest, ht, hm, rfl⟩ := Doc.eval_seq_hit.mp pair
    exact ⟨types, q, first, tpl, rest, expressionArguments_hit.mp ht, hm, rfl, rfl⟩
  · rintro ⟨types, q, first, tpl, rest, ht, hm, rfl, rfl⟩
    exact Doc.eval_map_hit.mpr ⟨(types, tpl), Doc.eval_seq_hit.mpr ⟨q, first, rest,
      expressionArguments_hit.mpr ht, hm, rfl⟩, rfl⟩

theorem genericCall_hit {required : Bool}
    (hit : Doc.eval src.entry src.bytes call ctx pos (genericCall (r := r) required) = .hit v stop tr) :
    ∃ types q first args rest, call .type_arguments_in_expression ctx pos = .hit types q first ∧
      call .arguments ctx q = .hit args stop rest ∧ v = .genericCall types.items args.items ∧
      tr = first.append rest := by
  obtain ⟨⟨types, args⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨q, first, rest, ht, ha, rfl⟩ := Doc.eval_seq_hit.mp pair
  refine ⟨types, q, first, args, rest, expressionArguments_hit.mp ht, ?_, rfl, rfl⟩
  cases required
  · exact ha
  obtain ⟨⟨_, _⟩, pair, rfl⟩ := Doc.eval_map_hit.mp ha
  obtain ⟨_, _, _, hp, h, rfl⟩ := Doc.eval_seq_hit.mp pair
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hp).1
  exact Doc.eval_cut_hit.mp h

theorem genericCall_missing {types : Delimited} {t : Token}
    (ht : call .type_arguments_in_expression ctx pos = .hit types stop tr)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok t) (hk : t.kind ≠ .leftParen) :
    Doc.eval src.entry src.bytes call ctx pos (genericCall (r := r) true) = .fail (.syntaxError t.span.start) := by
  have hit := (expressionArguments_hit (r := r) (src := src)).mpr ht
  rw [genericCall, Doc.eval, Doc.eval, hit]
  simp [Doc.eval, hs, hk]

theorem genericCall_rollback {types : Delimited}
    (ht : call .type_arguments_in_expression ctx pos = .hit types stop tr)
    (miss : call .arguments ctx stop = .fail .miss) :
    Doc.eval src.entry src.bytes call ctx pos (genericCall (r := r) false) = .fail .miss := by
  have hit := (expressionArguments_hit (r := r) (src := src)).mpr ht
  rw [genericCall, Doc.eval, Doc.eval, hit]
  simp [Doc.eval, miss]

end

private theorem chainChoice_hit {src : Read.Input} {pos stop : Nat} {ctx : Context} {v : Access}
    {call : Call Value} {tr : Derivation} {a b : Body .optional_chain Access}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.choice a b) = .hit v stop tr) :
    Doc.eval src.entry src.bytes call ctx pos a = .hit v stop tr ∨ Doc.eval src.entry src.bytes call ctx pos b = .hit v stop tr := by
  rw [Doc.eval] at hit
  split at hit
  · exact .inr hit
  · exact .inl hit

theorem chainMember_progress {typed : Bool} {src : Read.Input} {d pos stop : Nat} {ctx : Context} {v : Access}
    {tr : Derivation} (hp : pos ≤ src.bytes.length)
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (chainMember typed) = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  rcases chainChoice_hit hit with call | rest
  · obtain ⟨_, _, h, _⟩ := Doc.eval_tag_hit.mp call
    rcases chainChoice_hit h with plain | generic
    · obtain ⟨_, ha, _⟩ := Doc.eval_map_hit.mp plain
      exact Read.run_progress grammar_checked rfl hp ha
    obtain ⟨_, _, _, _, _, ht, ha, _⟩ := genericCall_hit generic
    have types := Read.run_progress grammar_checked rfl hp ht
    have args := Read.run_progress grammar_checked rfl types.2 ha
    exact ⟨Nat.lt_trans types.1 args.1, args.2⟩
  rcases chainChoice_hit rest with element | property
  · obtain ⟨_, _, h, _⟩ := Doc.eval_tag_hit.mp element
    obtain ⟨⟨_, _⟩, he, _⟩ := Doc.eval_map_hit.mp h
    obtain ⟨q, _, _, hg, hr, _⟩ := Doc.eval_seq_hit.mp he
    have eq : q = pos := by
      simp only [Doc.eval] at hg
      split at hg <;> cases hg
      rfl
    subst q
    exact Read.run_progress grammar_checked rfl hp hr
  obtain ⟨_, _, h, _⟩ := Doc.eval_tag_hit.mp property
  obtain ⟨⟨_, _⟩, hm, _⟩ := Doc.eval_map_hit.mp h
  obtain ⟨_, _, _, ht, hn, _⟩ := Doc.eval_seq_hit.mp hm
  obtain ⟨hs, hk, rfl, _⟩ := Read.normalToken_hit ht
  have bounds := Read.scan_progress (src := src) hs (by simp [hk])
  obtain ⟨⟨_, _⟩, hc, _⟩ := Doc.eval_map_hit.mp hn
  obtain ⟨_, _, _, hh, hr, _⟩ := Doc.eval_seq_hit.mp (Doc.eval_validate_hit.mp hc).1
  rw [Doc.eval_here] at hh
  cases hh
  obtain ⟨⟨_, _⟩, hx, _⟩ := Doc.eval_map_hit.mp hr
  obtain ⟨_, _, _, hv, ha, _⟩ := Doc.eval_seq_hit.mp hx
  obtain ⟨_, rfl, _⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hv).1
  have endPos := Read.run_progress grammar_checked rfl bounds.2 (Doc.eval_cut_hit.mp ha)
  exact ⟨Nat.lt_trans bounds.1 endPos.1, endPos.2⟩

end Spec.TypeScript.Full
