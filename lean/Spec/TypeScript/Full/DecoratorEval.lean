import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {d pos stop : Nat} {ctx : Context} {value : Node} {tr : Derivation}

theorem decorator_hit
    (hit : Read.run grammar src (d + 2) .decorator ctx pos = .hit value stop tr) :
    ∃ t expr inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .at ∧
      Read.run grammar src d .left_hand_side (ctx.enter .decorator) t.span.stop = .hit expr stop inner ∧
      value = Node.inContext ctx ⟨t.span.start, stop⟩ .decorator (.child expr .nil) ∧
      value.span.stop = stop ∧ value.flags = .ofContext ctx ∧
      tr = ⟨t :: inner.tokens, ⟨.decorator, "at", pos, stop⟩ ::
        ⟨.decorator_expression, "operand", t.span.stop, stop⟩ :: inner.marks⟩ := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos decorator = _ at hit
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, expr, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ht, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  obtain ⟨_, _, _, hc, he, rfl⟩ := Doc.eval_seq_hit.mp hr
  rw [Doc.eval_here] at he
  cases he
  rw [Doc.eval_cut_hit, Doc.eval] at hc
  split at hc
  · cases (Doc.eval_validate_hit.mp hc).2
  · change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx t.span.stop decoratorExpression = _ at hc
    obtain ⟨_, inner, hl, rfl⟩ := Doc.eval_tag_hit.mp hc
    exact ⟨t, expr, inner, hs, hk, hl, rfl, rfl, rfl, by simp [Derivation.append]⟩

theorem decorator_order {xs : List Node}
    (steps : Repeated (Read.run grammar src (d + 2) .decorator ctx) pos xs stop tr) :
    (∀ n ∈ xs, pos < n.span.stop ∧ n.span.stop ≤ stop) ∧
      xs.Pairwise (fun a b => a.span.stop < b.span.stop) := by
  induction steps with
  | stop => simp
  | @next p a q first xs last rest step lt tail ih =>
    obtain ⟨_, _, _, _, _, _, _, he, _⟩ := decorator_hit step
    have hq := Nat.le_trans (Nat.le_add_right q _) tail.bounds
    simp only [List.pairwise_cons, List.forall_mem_cons, he]
    exact ⟨⟨⟨lt, hq⟩, fun b hb => ⟨Nat.lt_trans lt (ih.1 b hb).1, (ih.1 b hb).2⟩⟩,
      fun b hb => (ih.1 b hb).1, ih.2⟩

theorem decoratorList_hit {items : Items Node}
    (hit : Read.run grammar src (d + 3) .decorator_list ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ items.values ≠ [] ∧
      ∃ inner, Repeated (Read.run grammar src (d + 2) .decorator ctx) pos items.values stop inner ∧
        items.values.Pairwise (fun a b => a.span.stop < b.span.stop) ∧
        tr = { inner with marks := ⟨.decorator_list, "decorators", pos, stop⟩ :: inner.marks } := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos decoratorList = _ at hit
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, head, xs, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, ha, h, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨q, first, _, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, rest, _, hs, hb, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_here] at ha hb
  cases ha
  cases hb
  rw [Doc.eval_ref] at hh
  obtain ⟨_, _, _, scanHead, _⟩ := decorator_hit hh
  have bounds := (Read.scan_valid (src := src) scanHead).1.1.bounds
  have progress := Read.run_progress grammar_checked rfl (Nat.le_trans bounds.1 bounds.2) hh
  have all := Repeated.next hh progress.1 (Doc.eval_many_hit.mp hs).2
  exact ⟨rfl, rfl, by simp, first.append rest, all, (decorator_order all).2,
    by simp [Derivation.append]⟩

end Spec.TypeScript.Full
