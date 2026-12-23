import Spec.TypeScript.Full.AssignmentOperator
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem modifierKeywords_distinct :
    ((modifierKeywords ++ [staticModifier]).map Leaf.token).Nodup ∧
    ((modifierKeywords ++ [staticModifier]).map (fun leaf => leaf.label.val)).Nodup ∧
    ((modifierKeywords ++ [staticModifier]).map Leaf.kind).Nodup := by decide +kernel

def modifierSelect (k : TokenKind) : Option (Leaf .modifier) :=
  (modifierKeywords ++ [staticModifier]).find? (fun x => k == x.token)

theorem modifierSelect_some {k : TokenKind} {x : Leaf .modifier} :
    modifierSelect k = some x ↔ x ∈ modifierKeywords ++ [staticModifier] ∧ k = x.token :=
  findToken_some modifierKeywords_distinct.1

theorem modifierSelect_node {k : TokenKind} {x : Leaf .modifier}
    (hs : modifierSelect k = some x) (t : Token) (flags : Flags) :
    keywordNode (modifierSelect k) t.span flags = some (.mk t.span x.kind (x.fields t) flags) := by
  rw [hs]
  have hm := (modifierSelect_some.mp hs).1
  simp only [modifierKeywords, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

private theorem modifierChoice_hit {xs : List (Leaf .modifier)}
    (hit : eval src call ctx pos (xs.foldr (fun leaf rest => .choice (modifierForm leaf) rest)
      (modifierForm staticModifier)) = .hit value stop tr) :
    ∃ leaf ∈ xs ++ [staticModifier], eval src call ctx pos (modifierForm leaf) = .hit value stop tr := by
  induction xs with
  | nil => exact ⟨staticModifier, by simp, hit⟩
  | cons x xs ih =>
    rw [List.foldr_cons, eval] at hit
    split at hit
    · obtain ⟨leaf, hm, he⟩ := ih hit
      exact ⟨leaf, List.mem_cons_of_mem _ hm, he⟩
    · exact ⟨x, by simp, hit⟩

theorem modifier_match (hit : eval src call ctx pos modifier = .hit value stop tr) :
    ∃ t leaf, scan src pos .normal ctx.mode = .ok t ∧ leaf ∈ modifierKeywords ++ [staticModifier] ∧
      t.kind = leaf.token ∧ (ctx.flags.typeProbe = false → t.flags = .plain) ∧
      eval src call ctx t.span.stop (.look (modifierFollow t.kind)) = .hit () t.span.stop {} ∧
      leaf.hit ctx pos t = .hit value stop tr := by
  obtain ⟨leaf, hm, he⟩ := modifierChoice_hit (xs := modifierKeywords) hit
  obtain ⟨_, _, ha, rfl⟩ := eval_tag_hit.mp he
  obtain ⟨t, hv, rfl⟩ := eval_mapWithContext_hit.mp ha
  obtain ⟨hs, hi⟩ := eval_validate_hit.mp hv
  obtain ⟨⟨_, ⟨⟩⟩, hp, rfl⟩ := eval_map_hit.mp hs
  obtain ⟨_, _, rest, ht, hg, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hscan, hk, rfl, rfl⟩ := normalToken_hit ht
  have zero : stop = t.span.stop ∧ rest = {} := by
    rw [eval] at hg
    split at hg <;> grind
  obtain ⟨rfl, rfl⟩ := zero
  refine ⟨t, leaf, hscan, hm, hk, ?_, by rw [hk]; exact hg, rfl⟩
  intro strict
  cases hf : t.flags with
  | mk fixed braced =>
    cases fixed <;> cases braced <;> simp [hf, strict] at hi <;> rfl

theorem modifier_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos modifier = .hit value stop tr) :
    ∃ t leaf, scan src pos .normal ctx.mode = .ok t ∧ leaf ∈ modifierKeywords ++ [staticModifier] ∧
      t.kind = leaf.token ∧ t.flags = .plain ∧
      eval src call ctx t.span.stop (.look (modifierFollow t.kind)) = .hit () t.span.stop {} ∧
      leaf.hit ctx pos t = .hit value stop tr := by
  obtain ⟨t, leaf, hs, hm, hk, hf, hg, he⟩ := modifier_match hit
  exact ⟨t, leaf, hs, hm, hk, hf strict, hg, he⟩

theorem modifier_static_iff {t : Token} (hs : scan src pos .normal ctx.mode = .ok t)
    (hit : eval src call ctx pos modifier = .hit value stop tr) :
    value.kind = .staticKeyword ↔ t.kind = .kwStatic := by
  have static : ∀ leaf ∈ modifierKeywords ++ [staticModifier],
      leaf.kind = .staticKeyword ↔ leaf.token = .kwStatic := by decide +kernel
  obtain ⟨_, leaf, ht, hm, hk, _, _, he⟩ := modifier_match hit
  rw [hs] at ht
  cases ht
  cases he
  rw [hk]
  exact static leaf hm

theorem constFollow_result {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (.look (modifierFollow .kwConst)) =
      if constFollows ctx t then .hit () pos {} else .fail .miss := by
  cases h : constFollows ctx t <;> simp [modifierFollow, eval, hs, h, Failure.speculate]

theorem constModifier_hit (hit : eval src call ctx pos modifier = .hit value stop tr)
    (kind : value.kind = .constKeyword) :
    ∃ t next, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwConst ∧
      stop = t.span.stop ∧ scan src stop .normal ctx.mode = .ok next ∧
      (ctx.flags.permitConstModifier = false → next.kind = .kwEnum) ∧
      (ctx.flags.permitConstModifier = true →
        next.precedingLineBreak = false ∧ canFollowModifier next = true) := by
  have keyword : ∀ leaf ∈ modifierKeywords ++ [staticModifier],
      leaf.kind = .constKeyword → leaf.token = .kwConst := by decide +kernel
  obtain ⟨t, leaf, hs, hm, hk, _, hg, he⟩ := modifier_match hit
  cases he
  have token := hk.trans (keyword leaf hm kind)
  rw [token] at hg
  cases hn : scan src t.span.stop .normal ctx.mode with
  | error => simp [modifierFollow, eval, hn, Failure.speculate] at hg
  | ok next =>
    rw [constFollow_result hn] at hg
    split at hg
    next ok =>
      refine ⟨t, next, hs, token, rfl, rfl, ?_⟩
      cases hp : ctx.flags.permitConstModifier <;> simpa [constFollows, hp] using ok
    · contradiction

end Spec.TypeScript.Full
