import Spec.TypeScript.Full.ReadDepth
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadModifierList
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.ModifierGroupOrder
import Spec.TypeScript.Full.ModifierListRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos stop d : Nat} {xs : List Node} {tr : Derivation}
  {items : Items Node} {extra : Rule → Bool}

theorem SpanOrder.length_add_le (order : SpanOrder pos stop xs) : xs.length + pos ≤ stop := by
  induction xs generalizing pos with
  | nil => simpa using order.progress
  | cons a xs ih =>
    obtain ⟨start, width, finish⟩ := order.bounds a (by simp)
    obtain ⟨after, pairs⟩ := List.pairwise_cons.mp order.ordered
    have tail : SpanOrder a.span.stop stop xs := by
      refine ⟨finish, ?_, pairs⟩
      intro b hb
      exact ⟨after b hb, (order.bounds b (List.mem_cons_of_mem _ hb)).2⟩
    rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 pos]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.lt_of_le_of_lt start width) _) (ih tail)

theorem SpanOrder.first_bounds (order : SpanOrder pos stop xs) (ne : xs ≠ []) :
    ∃ first, xs.head?.map (·.span.start) = some first ∧ pos ≤ first ∧ first < stop := by
  cases xs with
  | nil => exact False.elim (ne rfl)
  | cons a xs =>
    obtain ⟨lo, lt, hi⟩ := order.bounds a (by simp)
    exact ⟨a.span.start, rfl, lo, Nat.lt_of_lt_of_le lt hi⟩

private theorem deep_hit {src : Read.Input} {r : Rule} {v : Value r} (n : Nat)
    (hit : Read.run (incremental extra) src d r ctx pos = .hit v stop tr) :
    Read.run grammar src (d + n) r ctx pos = .hit v stop tr := by
  have done : ∀ s, Read.run (incremental extra) src d r ctx pos ≠ .fail (.pending s) := by
    intro s
    rw [hit]
    intro eq
    cases eq
  rw [Read.incremental_full done] at hit
  have ready : Read.run grammar src d r ctx pos ≠ .fail .exhausted := by simp [hit]
  exact (Read.run_mono (Nat.le_add_right d n) ready).trans hit

private theorem keyword_start {src : Read.Input}
    (hit : Read.run grammar src (d + 2) .modifier_list ctx pos = .hit items stop tr) :
    pos ≤ src.bytes.length := by
  rw [Read.run_modifier_list (d + 1), Read.modifierListReply, Read.modifierChunkReply] at hit
  cases first : Read.run grammar src (d + 1) .modifier ctx pos with
  | fail =>
    rw [first] at hit
    cases hit
  | hit =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifier = _ at first
    obtain ⟨_, _, hs, _⟩ := Read.modifier_match first
    have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
    exact Nat.le_trans bounds.1 bounds.2

private theorem decorator_start {src : Read.Input} (ne : xs ≠ [])
    (steps : Repeated (Read.run grammar src (d + 2) .decorator ctx) pos xs stop tr) :
    pos ≤ src.bytes.length := by
  cases steps with
  | stop => exact False.elim (ne rfl)
  | next step _ _ =>
    obtain ⟨_, _, _, hs, _⟩ := decorator_hit step
    have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
    exact Nat.le_trans bounds.1 bounds.2

theorem incremental_modifier_list_bounds {src : Read.Input}
    (hit : Read.run (incremental extra) src d .modifier_list ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ items.values ≠ [] ∧
      items.values.length + pos ≤ stop ∧ stop ≤ src.bytes.length ∧
      ∃ first, items.values.head?.map (·.span.start) = some first ∧ pos ≤ first ∧ first < stop := by
  have deep := deep_hit 2 hit
  obtain ⟨span, trailing, ne, _, order⟩ := modifierList_hit deep
  have progress := Read.run_progress grammar_checked rfl (keyword_start deep) deep
  exact ⟨span, trailing, ne, order.toSpanOrder.length_add_le, progress.2,
    order.toSpanOrder.first_bounds ne⟩

theorem incremental_decorator_list_bounds {src : Read.Input}
    (hit : Read.run (incremental extra) src d .decorator_list ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ items.values ≠ [] ∧
      items.values.length + pos ≤ stop ∧ stop ≤ src.bytes.length ∧
      ∃ first, items.values.head?.map (·.span.start) = some first ∧ pos ≤ first ∧ first < stop := by
  have deep := deep_hit 3 hit
  obtain ⟨span, trailing, ne, _, steps, _⟩ := decoratorList_hit deep
  have order := (GroupOrder.decorators deep).2.2.spans
  have progress := Read.run_progress grammar_checked rfl (decorator_start ne steps) deep
  exact ⟨span, trailing, ne, order.length_add_le, progress.2, order.first_bounds ne⟩

private theorem remaining_stop (valid : pos ≤ src.length)
    (steps : Repeated (fun q => nonStaticModifierReply src ctx q d) pos xs stop tr) :
    stop ≤ src.length := by
  induction steps with
  | stop => exact valid
  | next hit _ _ ih => exact ih (nonStaticModifier_progress hit).2

theorem modifierRest_bounds {fuel start : Nat} {values : List Node}
    (valid : pos ≤ src.length)
    (hit : modifierRest src ctx pos d start values fuel = .hit items stop tr) :
    items.values.length + pos ≤ stop + values.length ∧ stop ≤ src.length := by
  unfold modifierRest at hit
  split at hit
  · contradiction
  next xs q trace hg =>
    cases hit
    have steps := (gather_hit_iff.mp hg).2
    refine ⟨?_, remaining_stop valid steps⟩
    change (values ++ xs).length + pos ≤ _
    rw [List.length_append, Nat.add_assoc, Nat.add_comm xs.length pos, Nat.add_comm values.length]
    exact Nat.add_le_add_right steps.bounds _

end Spec.TypeScript.Full
