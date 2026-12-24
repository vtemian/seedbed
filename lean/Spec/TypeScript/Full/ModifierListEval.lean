import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ModifierEval
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos stop d : Nat} {xs : List Node} {tr : Derivation}

structure SpanOrder (pos stop : Nat) (xs : List Node) : Prop where
  progress : pos ≤ stop
  bounds : ∀ x ∈ xs, pos ≤ x.span.start ∧ x.span.start < x.span.stop ∧ x.span.stop ≤ stop
  ordered : xs.Pairwise (fun a b => a.span.stop ≤ b.span.start)

theorem SpanOrder.append {q : Nat} {ys : List Node}
    (left : SpanOrder pos q xs) (right : SpanOrder q stop ys) :
    SpanOrder pos stop (xs ++ ys) := by
  refine ⟨Nat.le_trans left.progress right.progress, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with ha | hb
    · obtain ⟨h, i, j⟩ := left.bounds x ha
      exact ⟨h, i, Nat.le_trans j right.progress⟩
    · obtain ⟨h, i, j⟩ := right.bounds x hb
      exact ⟨Nat.le_trans left.progress h, i, j⟩
  · exact List.pairwise_append.mpr ⟨left.ordered, right.ordered, fun a ha b hb =>
      Nat.le_trans (left.bounds a ha).2.2 (right.bounds b hb).1⟩

structure ModifierOrder (pos stop : Nat) (xs : List Node) (tokens : List Token) : Prop
    extends SpanOrder pos stop xs where
  spans : xs.map Node.span = tokens.map Token.span

theorem ModifierOrder.append {q : Nat} {ys : List Node} {first rest : List Token}
    (left : ModifierOrder pos q xs first) (right : ModifierOrder q stop ys rest) :
    ModifierOrder pos stop (xs ++ ys) (first ++ rest) :=
  ⟨left.toSpanOrder.append right.toSpanOrder, by simp [left.spans, right.spans]⟩

theorem leading_bound {ss : List Span} {n : Nat} {s : Span}
    (h : Covers n pos s.stop (ss ++ [s])) : pos ≤ s.start := by
  induction ss generalizing pos with
  | nil => exact Nat.le_of_eq h.1.symm
  | cons _ _ ih => exact Nat.le_trans h.2.1 (ih h.2.2)

private theorem modifier_single {x : Node}
    (hit : eval src (run grammar src d) ctx pos modifier = .hit x stop tr) :
    ModifierOrder pos stop [x] tr.tokens := by
  have ordinary : ∀ leaf ∈ modifierKeywords ++ [staticModifier], leaf.token ≠ .eof := by decide +kernel
  obtain ⟨t, leaf, hs, hm, hk, _, _, he⟩ := modifier_match hit
  cases he
  have valid := (scan_valid hs).1
  have ne : t.kind ≠ .eof := hk ▸ ordinary leaf hm
  have width : t.span.start < t.span.stop := by simpa [ne] using valid.2.2
  refine ⟨⟨valid.1.bounds.1, List.forall_mem_cons.mpr ⟨?_, by simp⟩, by simp⟩, rfl⟩
  exact ⟨leading_bound (s := t.span) (ss := t.leading.map Trivia.span) valid.1, width, Nat.le_refl _⟩

private theorem Read.modifier_single {src : Read.Input} {x : Node}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifier = .hit x stop tr) :
    ModifierOrder pos stop [x] tr.tokens := by
  have ordinary : ∀ leaf ∈ modifierKeywords ++ [staticModifier], leaf.token ≠ .eof := by decide +kernel
  obtain ⟨t, leaf, hs, hm, hk, _, _, he⟩ := Read.modifier_match hit
  cases he
  have valid := (Read.scan_valid (src := src) hs).1
  have ne : t.kind ≠ .eof := hk ▸ ordinary leaf hm
  have width : t.span.start < t.span.stop := by simpa [ne] using valid.2.2
  refine ⟨⟨valid.1.bounds.1, List.forall_mem_cons.mpr ⟨?_, by simp⟩, by simp⟩, rfl⟩
  exact ⟨valid.1.leading, width, Nat.le_refl _⟩

theorem nonStatic_order {r : Rule}
    (steps : Repeated (fun p => eval src (run grammar src (d + 1)) ctx p (nonStaticModifier (r := r)))
      pos xs stop tr) : xs.countP isStaticModifier = 0 ∧ ModifierOrder pos stop xs tr.tokens := by
  induction steps with
  | stop => exact ⟨rfl, ⟨Nat.le_refl _, by simp, by simp⟩, rfl⟩
  | @next p a q first ys last rest step _ _ ih =>
    obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp step
    obtain ⟨_, _, _, hg, hc, rfl⟩ := eval_seq_hit.mp hp
    cases hs : scan src p .normal ctx.mode with
    | error => simp [eval, hs] at hg
    | ok token =>
      rw [peek_guard _ hs] at hg
      split at hg
      next ok =>
        cases hg
        change eval src (run grammar src d) ctx p modifier = _ at hc
        have hn : isStaticModifier a = false := by
          simpa [isStaticModifier, modifier_static_iff hs hc] using ok
        exact ⟨by simp [hn, ih.1], (modifier_single hc).append ih.2⟩
      · contradiction

theorem Read.nonStatic_order {src : Read.Input} {r : Rule}
    (steps : Repeated (fun p => Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx p (nonStaticModifier (r := r)))
      pos xs stop tr) : xs.countP isStaticModifier = 0 ∧ ModifierOrder pos stop xs tr.tokens := by
  induction steps with
  | stop => exact ⟨rfl, ⟨Nat.le_refl _, by simp, by simp⟩, rfl⟩
  | @next p a q first ys last rest step _ _ ih =>
    obtain ⟨⟨t, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp step
    obtain ⟨_, _, _, hg, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
    | error => simp [Doc.eval, hs] at hg
    | ok token =>
      rw [Doc.peek_guard _ hs] at hg
      split at hg
      next ok =>
        cases hg
        change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p modifier = _ at hc
        have hn : isStaticModifier a = false := by
          simpa [isStaticModifier, Read.modifier_static_iff hs hc] using ok
        exact ⟨by simp [hn, ih.1], (Read.modifier_single hc).append ih.2⟩
      · contradiction

theorem modifierChunk_hit {src : Read.Input}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos modifierChunk = .hit xs stop tr) :
    xs ≠ [] ∧ xs.countP isStaticModifier ≤ 1 ∧ ModifierOrder pos stop xs tr.tokens := by
  obtain ⟨⟨head, rest⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hz, order⟩ := Read.nonStatic_order (Doc.eval_many_hit.mp ht).2
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifier = _ at hh
  refine ⟨by simp, ?_, (Read.modifier_single hh).append order⟩
  rw [List.countP_cons, hz]
  split <;> decide

theorem modifierList_hit {src : Read.Input} {items : Items Node}
    (hit : Read.run grammar src (d + 2) .modifier_list ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ items.values ≠ [] ∧
      items.values.countP isStaticModifier ≤ 1 ∧ ModifierOrder pos stop items.values tr.tokens := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos modifierList = _ at hit
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, ⟨first, more⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, ha, h, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hs, hb, rfl⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval_here] at ha hb
  cases ha
  cases hb
  cases more with
  | none =>
    simpa [Derivation.append] using modifierChunk_hit (Doc.eval_suffix_none.mp hs).1
  | some rest =>
    obtain ⟨_, _, _, h1, enabled, h2, rfl⟩ := Doc.eval_suffix_some.mp hs
    obtain ⟨hn, _, left⟩ := modifierChunk_hit h1
    obtain ⟨_, hc, right⟩ := modifierChunk_hit h2
    have hz : first.countP isStaticModifier = 0 := by
      simpa [List.countP_eq_zero, List.any_eq_false] using enabled
    exact ⟨rfl, rfl, by simp [hn], by simpa [hz] using hc,
      by simpa [Derivation.append] using left.append right⟩

end Spec.TypeScript.Full
