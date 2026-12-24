import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModifierGroupHit
import Spec.TypeScript.Full.ModifierListKinds

namespace Spec.TypeScript.Full

open Initial

theorem modifierKinds_append (xs ys : List Node) :
    modifierKinds (xs ++ ys) = (modifierKinds xs && modifierKinds ys) :=
  List.all_append ..

namespace ModifierKinds

variable {src : Read.Input} {ctx : Context} {pos stop d : Nat} {xs : List Node} {tr : Derivation}
  {x : Node} {items : Items Node} {r : Rule}

private theorem single (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifier = .hit x stop tr) :
    (x.kind != .metaProperty) = true := by
  have safe : ∀ leaf ∈ modifierKeywords ++ [staticModifier], (leaf.kind != .metaProperty) = true :=
    by decide +kernel
  obtain ⟨_, leaf, _, member, _, _, _, node⟩ := Read.modifier_match hit
  cases node
  exact safe leaf member

private theorem rest
    (seq : Repeated (fun p => Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx p (nonStaticModifier (r := r)))
      pos xs stop tr) : modifierKinds xs = true := by
  induction seq with
  | stop => rfl
  | @next p a _ _ _ _ _ step _ _ ih =>
    obtain ⟨⟨t, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp step
    obtain ⟨_, _, _, hg, hc, _⟩ := Doc.eval_seq_hit.mp hp
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
    | error => simp [Doc.eval, hs] at hg
    | ok token =>
      rw [Doc.peek_guard _ hs] at hg
      split at hg
      · cases hg
        change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p modifier = _ at hc
        exact Bool.and_eq_true_iff.mpr ⟨single hc, ih⟩
      · contradiction

private theorem chunk
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos modifierChunk = .hit xs stop tr) :
    modifierKinds xs = true := by
  obtain ⟨⟨head, tail⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hh, ht, _⟩ := Doc.eval_seq_hit.mp hp
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifier = _ at hh
  exact Bool.and_eq_true_iff.mpr ⟨single hh, rest (Doc.eval_many_hit.mp ht).2⟩

private theorem keywords
    (hit : Read.run grammar src (d + 2) .modifier_list ctx pos = .hit items stop tr) :
    modifierKinds items.values = true := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos modifierList = _ at hit
  obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, ⟨first, more⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, _, h, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hs, _, _⟩ := Doc.eval_seq_hit.mp h
  cases more with
  | none => simpa using chunk (Doc.eval_suffix_none.mp hs).1
  | some tail =>
    obtain ⟨_, _, _, h1, _, h2, _⟩ := Doc.eval_suffix_some.mp hs
    simpa [modifierKinds_append] using And.intro (chunk h1) (chunk h2)

private theorem decorators
    (hit : Read.run grammar src (d + 3) .decorator_list ctx pos = .hit items stop tr) :
    modifierKinds items.values = true := by
  obtain ⟨_, _, _, _, steps, _⟩ := decoratorList_hit hit
  suffices ∀ {p q : Nat} {xs : List Node} {tr : Derivation},
      Repeated (Read.run grammar src (d + 2) .decorator ctx) p xs q tr → modifierKinds xs = true from
    this steps
  intro p q xs tr seq
  induction seq with
  | stop => rfl
  | next step _ _ ih =>
    obtain ⟨_, _, _, _, _, _, node, _⟩ := decorator_hit step
    rw [node]
    exact ih

private theorem trailing
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (trailingModifiers (r := r)) = .hit xs stop tr) :
    modifierKinds xs = true := by
  obtain ⟨⟨ds, ns⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hd, hn, _⟩ := Doc.eval_seq_hit.mp hp
  rw [Doc.eval_ref] at hd
  rw [modifierKinds_append, decorators hd, rest (Doc.eval_many_hit.mp hn).2]
  rfl

private theorem group
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (keywordGroups (r := r)) = .hit xs stop tr) :
    modifierKinds xs = true := by
  obtain ⟨⟨⟨first, more⟩, last⟩, hs, rfl⟩ := Doc.eval_map_hit.mp hit
  cases last with
  | none =>
    obtain ⟨_, _, _, hk, hm, _⟩ := Doc.eval_seq_hit.mp (Doc.eval_suffix_none.mp hs).1
    rw [Doc.eval_ref] at hk
    cases more with
    | none => simpa using keywords hk
    | some mid =>
      simp [modifierKinds_append, keywords hk, trailing (Doc.eval_opt_some.mp hm)]
  | some tail =>
    obtain ⟨_, _, _, hp, allow, hr, _⟩ := Doc.eval_suffix_some.mp hs
    obtain ⟨_, _, _, hk, hm, _⟩ := Doc.eval_seq_hit.mp hp
    rw [Doc.eval_ref] at hk hr
    cases more with
    | none => cases allow
    | some mid => simp [modifierKinds_append, keywords hk, keywords hr, trailing (Doc.eval_opt_some.mp hm)]

theorem groups {extra : Rule → Bool}
    (hit : modifierGroupsReply src d extra ctx pos = .hit items stop tr) :
    modifierKinds items.values = true := by
  rw [← eval_modifierGroups (src := src) (r := .parameter)] at hit
  have fill := Read.eval_pendingStable src (Read.run_stable (incremental_unrestrict extra) src d)
    ctx pos (modifierGroups (r := .parameter))
  rw [fill.fixed (by simp [hit])] at hit
  have stable := eval_stable src (run_stable grammar src d 3) ctx pos (modifierGroups (r := .parameter))
  rw [stable.resolve_left (by simp [hit])] at hit
  obtain ⟨⟨_, values, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, _, h, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hg, _, _⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval] at hg
  split at hg
  · exact group hg
  · obtain ⟨⟨ds, tail⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hg
    obtain ⟨_, _, _, hd, hr, _⟩ := Doc.eval_seq_hit.mp pair
    rw [Doc.eval_ref] at hd
    cases tail with
    | none => simpa using decorators hd
    | some xs => simp [modifierKinds_append, decorators hd, group (Doc.eval_opt_some.mp hr)]

end ModifierKinds

end Spec.TypeScript.Full
