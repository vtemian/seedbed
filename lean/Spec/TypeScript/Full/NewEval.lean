import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos stop d : Nat} {tr : Derivation} {value : Node}

theorem memberExpression_hit {src : Read.Input}
    (hit : Read.run grammar src (d + 1) .member_expression ctx pos = .hit value stop tr) :
    ∃ head q first xs rest, Read.run grammar src d .primary_expression ctx pos = .hit head q first ∧
      Repeated (fun p => Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p constructorSuffix) q xs stop rest ∧
      (∀ a ∈ xs, q < a.stop ∧ a.stop ≤ stop) ∧ xs.Pairwise (fun a b => a.stop < b.stop) ∧
      value = xs.foldl (Suffix.apply ctx) head ∧
      tr = { first with marks := ⟨.member_expression, "primary", pos, q⟩ :: first.marks }.append rest := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos memberExpression = _ at hit
  obtain ⟨⟨head, xs⟩, h, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, rest, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, first, hc, rfl⟩ := Doc.eval_tag_hit.mp hh
  have steps := (Doc.eval_many_hit.mp ht).2
  have ordered := accessSuffixes_order steps
  exact ⟨head, q, first, xs, rest, hc, steps, ordered.1, ordered.2, rfl, rfl⟩

private theorem constructorLead_hit {src : Read.Input} {call : Call Value} {t : Token}
    (hit : Doc.eval src.entry src.bytes call ctx pos constructorLead = .hit t stop tr) :
    stop = pos ∧ tr = {} := by
  have hg := (Doc.eval_validate_hit.mp hit).1
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> simp [Doc.eval, hs] at hg
  split at hg <;> simp_all

theorem constructorEnd_error {call : Call Value} {t : Token}
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .questionDot) :
    eval src call ctx pos constructorEnd = .fail (.syntaxError t.span.start) := by
  simp [constructorEnd, eval, hs, hk]

theorem newExpression_hit {src : Read.Input}
    (hit : Read.run grammar src (d + 1) .new_expression ctx pos = .hit value stop tr) :
    ∃ kw ctor q member next args, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwNew ∧
      Read.run grammar src d .member_expression ctx kw.span.stop = .hit ctor q member ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok next ∧ next.kind ≠ .questionDot ∧
      value = Node.construct ctx kw ctor args stop ∧
      match args with
      | none => Read.run grammar src d .arguments ctx q = .fail .miss ∧ stop = q ∧
          tr.tokens = kw :: member.tokens
      | some a => ∃ inner, Read.run grammar src d .arguments ctx q = .hit a stop inner ∧
          tr.tokens = kw :: (member.tokens ++ inner.tokens) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos newExpression = _ at hit
  obtain ⟨⟨⟨kw, ctor⟩, args, _⟩, h, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hh
  obtain ⟨⟨_, _, _, next⟩, hs, he⟩ := Doc.eval_map_hit.mp hm
  cases he
  obtain ⟨_, _, _, hk, hl, rfl⟩ := Doc.eval_seq_hit.mp hs
  obtain ⟨hw, hn, rfl, rfl⟩ := Read.normalToken_hit hk
  obtain ⟨_, _, _, hg, hc, rfl⟩ := Doc.eval_seq_hit.mp hl
  obtain ⟨rfl, rfl⟩ := constructorLead_hit hg
  obtain ⟨_, member, _, hv, hp, rfl⟩ := Doc.eval_seq_hit.mp hc
  obtain ⟨hp, hne⟩ := Doc.eval_validate_hit.mp hp
  obtain ⟨htok, rfl, rfl⟩ := Doc.peek_hit_iff.mp hp
  obtain ⟨_, _, _, ha, he, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_here] at he
  cases he
  refine ⟨kw, ctor, q, member, next, args, hw, hn, Doc.eval_cut_hit.mp hv, htok, by simpa using hne, rfl, ?_⟩
  cases args with
  | none =>
    obtain ⟨miss, rfl, rfl⟩ := Doc.eval_opt_none.mp ha
    rw [constructorArguments, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref] at miss
    cases hx : Read.run grammar src d .arguments ctx stop <;>
      simp [hx, markReply, Derivation.append] at miss ⊢
    exact miss
  | some a =>
    obtain ⟨_, inner, hc, rfl⟩ := Doc.eval_tag_hit.mp (Doc.eval_opt_some.mp ha)
    exact ⟨inner, hc, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
