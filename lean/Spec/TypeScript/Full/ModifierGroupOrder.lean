import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.DecoratorEval
import Spec.TypeScript.Full.ModifierListEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos stop d : Nat} {xs : List Node} {tr : Derivation}
  {items : Items Node}

structure GroupOrder (pos stop : Nat) (xs : List Node) : Prop where
  spans : SpanOrder pos stop xs
  statics : xs.countP isStaticModifier ≤ 1

theorem GroupOrder.append {q : Nat} {ys : List Node}
    (left : GroupOrder pos q xs) (right : GroupOrder q stop ys)
    (zero : xs.countP isStaticModifier = 0 ∨ ys.countP isStaticModifier = 0) :
    GroupOrder pos stop (xs ++ ys) := by
  refine ⟨left.spans.append right.spans, ?_⟩
  rcases zero with h | h
  · simpa [h] using right.statics
  · simpa [h] using left.statics

theorem GroupOrder.keywords
    (hit : Read.run grammar src (d + 3) .modifier_list ctx pos = .hit items stop tr) :
    items.values ≠ [] ∧ GroupOrder pos stop items.values := by
  obtain ⟨_, _, ne, hc, order⟩ := modifierList_hit (d := d + 1) hit
  exact ⟨ne, order.toSpanOrder, hc⟩

theorem GroupOrder.nonStatic {r : Rule}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (.many (nonStaticModifier (r := r))) =
      .hit xs stop tr) :
    xs.countP isStaticModifier = 0 ∧ GroupOrder pos stop xs := by
  obtain ⟨hz, order⟩ := Read.nonStatic_order (d := d + 2) (Doc.eval_many_hit.mp hit).2
  exact ⟨hz, order.toSpanOrder, by simp [hz]⟩

private theorem decorator_spans
    (steps : Repeated (Read.run grammar src (d + 2) .decorator ctx) pos xs stop tr) :
    xs.countP isStaticModifier = 0 ∧ SpanOrder pos stop xs := by
  induction steps with
  | stop => exact ⟨rfl, Nat.le_refl _, by simp, by simp⟩
  | @next p a q first ys last rest step lt _ ih =>
    obtain ⟨t, _, _, hs, hk, he, node, hstop, _⟩ := decorator_hit step
    have valid := (Read.scan_valid (src := src) hs).1
    have width : t.span.start < t.span.stop := by simpa [hk] using valid.2.2
    have progress := Read.run_progress grammar_checked rfl valid.1.bounds.2 he
    have start : a.span.start = t.span.start := by rw [node]; rfl
    have single : SpanOrder p q [a] := by
      refine ⟨Nat.le_of_lt lt, List.forall_mem_cons.mpr ⟨?_, by simp⟩, by simp⟩
      rw [start, hstop]
      exact ⟨valid.1.leading,
        Nat.lt_trans width progress.1, Nat.le_refl _⟩
    have hn : isStaticModifier a = false := by rw [node]; rfl
    exact ⟨by simp [hn, ih.1], single.append ih.2⟩

theorem GroupOrder.decorators
    (hit : Read.run grammar src (d + 3) .decorator_list ctx pos = .hit items stop tr) :
    items.values ≠ [] ∧ items.values.countP isStaticModifier = 0 ∧ GroupOrder pos stop items.values := by
  obtain ⟨_, _, ne, _, steps, _⟩ := decoratorList_hit hit
  obtain ⟨hz, order⟩ := decorator_spans steps
  exact ⟨ne, hz, order, by simp [hz]⟩

end Spec.TypeScript.Full
