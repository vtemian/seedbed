import Proofs.TypeScript.Parser.DriverLoop
import Proofs.TypeScript.Parser.FullItems
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.list

open Spec.TypeScript

structure Head.Valid (src : Source) (s : full.Parser) (head : Head)
    (v : Initial.Items Full.Node) : Prop where
  rel : full.ItemsRel src s head.items v head.items.span.stop.val
  ids : full.Resolved src s head.items.values.val v.values
  size : head.items.values.val.length ≤ head.items.span.stop.val
  lo : head.start.val ≤ head.items.span.start.val

theorem Head.Valid.grow {src : Source} {s t : full.Parser} {head : Head}
    {v : Initial.Items Full.Node} (h : head.Valid src s v) (ext : full.Extends s t) :
    head.Valid src t v :=
  ⟨h.rel.grow ext.2.2.1, h.ids.grow ext.2.2.1, h.size, h.lo⟩

theorem Head.Valid.initial (src : Source) (s : full.Parser) (saved start depth : Usize)
    (context : full.Context) (pos : Usize) (lo : start.val ≤ pos.val) (hi : pos.val ≤ src.length) :
    Head.Valid src s ⟨saved, start, depth, context,
      ⟨⟨pos, pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩ ⟨⟨pos.val, pos.val⟩, [], false⟩ := by
  let items : full.Items := ⟨⟨pos, pos⟩, alloc.vec.Vec.new full.NodeId, false⟩
  have ids : full.Resolved src s items.values.val [] := rfl
  exact ⟨ids.toItems (items := items) (Nat.le_refl _) hi, ids, Nat.zero_le _, lo⟩

def child (head : Head) : full.Request :=
  ⟨head.items.span.stop, head.depth, { head.context with allow_in := true }⟩

theorem begin_eq (saved : Usize) (q : full.Request) (left : text.Span) :
    «begin» saved q left = ok ⟨saved, left.start, q.depth, q.context,
      ⟨⟨left.stop, left.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩ := rfl

theorem append_spec (src : Slice U8) (s : full.Parser) (head : Head) (item : full.Parsed)
    (stop : Usize) (trailing : Bool) {v : Initial.Items Full.Node} {value : Full.Node}
    (h : head.Valid (specSource src) s v) (means : full.Means (specSource src) s item.id value)
    (lt : head.items.span.stop.val < stop.val) (hi : stop.val ≤ (specSource src).length) :
    append head item stop trailing ⦃ next =>
      next.saved = head.saved ∧ next.start = head.start ∧ next.depth = head.depth ∧
      next.context = head.context ∧ next.items.trailing_comma = trailing ∧
      next.Valid (specSource src) s ⟨⟨v.span.start, stop.val⟩, v.values ++ [value], trailing⟩ ⦄ := by
  unfold append
  have room := Nat.lt_of_le_of_lt h.size lt
  step with alloc.vec.Vec.push_spec head.items.values item.id (by scalar_tac) as ⟨xs, hx⟩
  let items : full.Items := ⟨⟨head.items.span.start, stop⟩, xs, trailing⟩
  have ids : full.Resolved (specSource src) s xs.val (v.values ++ [value]) := by
    rw [hx]
    exact h.ids.push means
  have size : xs.val.length ≤ stop.val := by
    rw [hx, List.length_append, List.length_singleton]
    exact room
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ids, size, h.lo⟩
  rw [h.rel.span]
  exact ids.toItems (items := items) (h.rel.bounds.1.trans lt.le) hi

end seedbed_typescript.parser.driver.list
