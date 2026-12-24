import Spec.TypeScript.Full.ReadDepth
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ObjectPropertyRun
import Spec.TypeScript.Full.ComputedNameRun
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.RunHitLe

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {pos d q stop : Nat} {ctx : Context} {v : Node} {tr : Derivation}
  {t : Token} {extra : Rule → Bool} {items : Items Node} {xs : List Node} {r : Rule}

private theorem firstKeyword (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos modifierChunk = .hit xs stop tr) :
    ∃ a rest, xs = a :: rest ∧ a.span.start = t.span.start := by
  obtain ⟨⟨a, rest⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, first, _, _⟩ := Doc.eval_seq_hit.mp pair
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos modifier = _ at first
  obtain ⟨_, _, scanEq, _, _, _, _, eq⟩ := Read.modifier_match first
  rw [hs] at scanEq
  cases scanEq
  cases eq
  exact ⟨_, rest, rfl, rfl⟩

private theorem firstKeywords (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Read.run grammar src (d + 3) .modifier_list ctx pos = .hit items stop tr) :
    ∃ a rest, items.values = a :: rest ∧ a.span.start = t.span.start := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos modifierList = _ at hit
  obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, ⟨first, more⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, ha, h, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hfirst, _, _⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval_here] at ha
  cases ha
  cases more with
  | none =>
    obtain ⟨a, _, eq, same⟩ := firstKeyword hs (Doc.eval_suffix_none.mp hfirst).1
    simp only [eq, List.cons_append]
    exact ⟨a, _, rfl, same⟩
  | some rest =>
    obtain ⟨_, _, _, front, _⟩ := Doc.eval_suffix_some.mp hfirst
    obtain ⟨a, _, eq, same⟩ := firstKeyword hs front
    simp only [eq, List.cons_append]
    exact ⟨a, _, rfl, same⟩

private theorem firstGroup (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (keywordGroups (r := r)) = .hit xs stop tr) :
    ∃ a rest, xs = a :: rest ∧ a.span.start = t.span.start := by
  obtain ⟨⟨⟨first, more⟩, last⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hit
  cases last with
  | none =>
    obtain ⟨_, _, _, key, _, _⟩ := Doc.eval_seq_hit.mp (Doc.eval_suffix_none.mp pair).1
    rw [Doc.eval_ref] at key
    obtain ⟨a, _, eq, same⟩ := firstKeywords hs key
    simp only [eq, List.cons_append]
    exact ⟨a, _, rfl, same⟩
  | some tail =>
    obtain ⟨_, _, _, leading, _⟩ := Doc.eval_suffix_some.mp pair
    obtain ⟨_, _, _, key, _, _⟩ := Doc.eval_seq_hit.mp leading
    rw [Doc.eval_ref] at key
    obtain ⟨a, _, eq, same⟩ := firstKeywords hs key
    simp only [eq, List.cons_append]
    exact ⟨a, _, rfl, same⟩

private theorem firstDecorators (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Read.run grammar src (d + 3) .decorator_list ctx pos = .hit items stop tr) :
    ∃ a rest, items.values = a :: rest ∧ a.span.start = t.span.start := by
  obtain ⟨_, _, ne, _, steps, _⟩ := decoratorList_hit hit
  generalize he : items.values = ys at steps ne
  cases steps with
  | stop => exact False.elim (ne rfl)
  | next step _ _ =>
    obtain ⟨_, _, _, scanEq, _, _, same, _⟩ := decorator_hit step
    rw [hs] at scanEq
    cases scanEq
    exact ⟨_, _, rfl, by rw [same]; rfl⟩

private theorem firstModifier (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (modifierGroups (r := r)) =
      .hit items stop tr) :
    items.values.head?.map (·.span.start) = some t.span.start := by
  obtain ⟨⟨_, values, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, ha, h, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hg, _, _⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval_here] at ha
  cases ha
  rw [Doc.eval] at hg
  split at hg
  · obtain ⟨_, _, eq, same⟩ := firstGroup hs hg
    simp [eq, same]
  · obtain ⟨⟨_, _⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hg
    obtain ⟨_, _, _, hd, _, _⟩ := Doc.eval_seq_hit.mp pair
    rw [Doc.eval_ref] at hd
    obtain ⟨_, _, eq, same⟩ := firstDecorators hs hd
    simp [eq, same]

theorem objectModifiers_bound (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : modifierGroupsReply src d extra ctx pos = .hit items stop tr) : t.span.start ≤ stop := by
  obtain ⟨p, head, bound⟩ := modifierGroupsReply_head hit
  rw [← eval_modifierGroups (src := src) (r := .property)] at hit
  have fill := Read.eval_pendingStable src (Read.run_stable (incremental_unrestrict extra) src d)
    ctx pos (modifierGroups (r := .property))
  rw [fill.fixed (by simp [hit])] at hit
  have stable := eval_stable src (run_stable grammar src d 3) ctx pos (modifierGroups (r := .property))
  rw [stable.resolve_left (by simp [hit])] at hit
  rw [firstModifier hs hit] at head
  cases head
  exact bound

theorem objectReference_bound (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Read.run (incremental extra) src d .identifier_reference ctx pos = .hit v stop tr) :
    t.span.stop ≤ stop := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases full
  | succ d =>
    rw [Read.run_identifier_reference, hs, nameReply] at full
    split at full <;> cases full
    exact Nat.le_refl _

private theorem computedStop (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Read.run grammar src (d + 1) .computed_name ctx pos = .hit v stop tr) :
    t.span.stop ≤ stop := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos computedName = _ at hit
  rw [eval_computedName (src := src), computedNameReply, bracketReply] at hit
  simp only [hs] at hit
  split at hit
  · rw [bracketFinish] at hit
    cases he : Read.run grammar src d .expression (ctx.enter .allowIn) t.span.stop with
    | fail why => cases why <;> simp [he, cutReply] at hit
    | hit value m first =>
      simp only [he, cutReply] at hit
      split at hit
      · contradiction
      next _ hright =>
        split at hit
        · cases hit
          exact Nat.le_trans (Read.run_hit_le he) (Read.scan_valid (src := src) hright).1.1.bounds.1
        contradiction
  contradiction

theorem objectName_bound (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Read.run (incremental extra) src d .property_name ctx pos = .hit v stop tr) :
    t.span.stop ≤ stop := by
  have full := incremental_hit_full hit
  have ready : Read.run grammar src d .property_name ctx pos ≠ .fail .exhausted := by simp [full]
  have deep := (Read.run_mono (Nat.le_add_right d 2) ready).trans full
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos propertyName = _ at deep
  rw [eval_propertyName (src := src), propertyNameReply] at deep
  simp only [hs] at deep
  cases found : propertyLiterals.find? (fun x => t.kind == x.token) with
  | some x =>
    rw [found] at deep
    cases deep
    exact Nat.le_refl _
  | none =>
    rw [found] at deep
    cases hc : Read.run grammar src (d + 1) .computed_name ctx pos with
    | hit value p first =>
      rw [hc] at deep
      cases deep
      exact computedStop hs hc
    | fail why =>
      rw [hc] at deep
      cases why <;> simp only [choiceReply, markReply] at deep <;> try contradiction
      simp only [Read.run_private_name, hs, Leaf.read, Read.run_property_identifier, nameReply] at deep
      by_cases encoded : t.kind = privateLeaf.token <;>
        cases nk : NameRole.property.accepts t.kind <;>
        simp [encoded, nk, Leaf.hit] at deep
      all_goals exact Nat.le_of_eq deep.2.1

end Spec.TypeScript.Full
