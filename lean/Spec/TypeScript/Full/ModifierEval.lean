import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

private theorem Read.modifierChoice_hit {src : Read.Input} {xs : List (Leaf .modifier)}
    (hit : Doc.eval src.entry src.bytes call ctx pos (xs.foldr (fun leaf rest => .choice (modifierForm leaf) rest)
      (modifierForm staticModifier)) = .hit value stop tr) :
    ∃ leaf ∈ xs ++ [staticModifier], Doc.eval src.entry src.bytes call ctx pos (modifierForm leaf) = .hit value stop tr := by
  induction xs with
  | nil => exact ⟨staticModifier, by simp, hit⟩
  | cons x xs ih =>
    rw [List.foldr_cons, Doc.eval] at hit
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

theorem Read.modifier_match {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos modifier = .hit value stop tr) :
    ∃ t leaf, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ leaf ∈ modifierKeywords ++ [staticModifier] ∧
      t.kind = leaf.token ∧ (ctx.flags.typeProbe = false → t.flags = .plain) ∧
      Doc.eval src.entry src.bytes call ctx t.span.stop (.look (modifierFollow t.kind)) = .hit () t.span.stop {} ∧
      leaf.hit ctx pos t = .hit value stop tr := by
  obtain ⟨leaf, hm, he⟩ := Read.modifierChoice_hit (xs := modifierKeywords) hit
  obtain ⟨_, _, ha, rfl⟩ := Doc.eval_tag_hit.mp he
  obtain ⟨t, hv, rfl⟩ := Doc.eval_mapWithContext_hit.mp ha
  obtain ⟨hs, hi⟩ := Doc.eval_validate_hit.mp hv
  obtain ⟨⟨_, ⟨⟩⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hs
  obtain ⟨_, _, rest, ht, hg, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hscan, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  have zero : stop = t.span.stop ∧ rest = {} := by
    rw [Doc.eval] at hg
    split at hg <;> grind
  obtain ⟨rfl, rfl⟩ := zero
  refine ⟨t, leaf, hscan, hm, hk, ?_, by rw [hk]; exact hg, rfl⟩
  intro strict
  cases hf : t.flags with
  | mk fixed braced =>
    cases fixed <;> cases braced <;> simp [hf, strict] at hi <;> rfl

theorem modifier_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos modifier = .hit value stop tr) :
    ∃ t leaf, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ leaf ∈ modifierKeywords ++ [staticModifier] ∧
      t.kind = leaf.token ∧ t.flags = .plain ∧
      Doc.eval src.entry src.bytes call ctx t.span.stop (.look (modifierFollow t.kind)) = .hit () t.span.stop {} ∧
      leaf.hit ctx pos t = .hit value stop tr := by
  obtain ⟨t, leaf, hs, hm, hk, hf, hg, he⟩ := Read.modifier_match hit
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

theorem Read.modifier_static_iff {src : Read.Input} {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Doc.eval src.entry src.bytes call ctx pos modifier = .hit value stop tr) :
    value.kind = .staticKeyword ↔ t.kind = .kwStatic := by
  have static : ∀ leaf ∈ modifierKeywords ++ [staticModifier],
      leaf.kind = .staticKeyword ↔ leaf.token = .kwStatic := by decide +kernel
  obtain ⟨_, leaf, ht, hm, hk, _, _, he⟩ := Read.modifier_match hit
  rw [hs] at ht
  cases ht
  cases he
  rw [hk]
  exact static leaf hm

theorem constFollow_result {src : Read.Input} {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (.look (modifierFollow .kwConst)) =
      if constFollows ctx t then .hit () pos {} else .fail .miss := by
  cases h : constFollows ctx t <;> simp [modifierFollow, Doc.eval, hs, h, Failure.speculate]

theorem constModifier_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos modifier = .hit value stop tr)
    (kind : value.kind = .constKeyword) :
    ∃ t next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwConst ∧
      stop = t.span.stop ∧ Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok next ∧
      (ctx.flags.permitConstModifier = false → next.kind = .kwEnum) ∧
      (ctx.flags.permitConstModifier = true →
        next.precedingLineBreak = false ∧ canFollowModifier next = true) := by
  have keyword : ∀ leaf ∈ modifierKeywords ++ [staticModifier],
      leaf.kind = .constKeyword → leaf.token = .kwConst := by decide +kernel
  obtain ⟨t, leaf, hs, hm, hk, _, hg, he⟩ := Read.modifier_match hit
  cases he
  have token := hk.trans (keyword leaf hm kind)
  rw [token] at hg
  cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => simp [modifierFollow, Doc.eval, hn, Failure.speculate] at hg
  | ok next =>
    rw [constFollow_result hn] at hg
    split at hg
    next ok =>
      refine ⟨t, next, hs, token, rfl, rfl, ?_⟩
      cases hp : ctx.flags.permitConstModifier <;> simpa [constFollows, hp] using ok
    · contradiction

end Spec.TypeScript.Full
