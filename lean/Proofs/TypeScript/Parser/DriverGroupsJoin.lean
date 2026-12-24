import Proofs.TypeScript.Parser.FullItems
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

namespace full

variable {src : Source} {s : Parser} {items : Items} {v : Initial.Items Full.Node} {stop : Nat}

theorem ItemsRel.resolved (h : ItemsRel src s items v stop) :
    Resolved src s items.values.val v.values := by
  have result := h.2
  rw [resolveItems, ite_eq_left h.bounds] at result
  obtain ⟨_, ids, rfl⟩ := Option.map_eq_some_iff.mp result
  exact ids

theorem ItemsRel.length (h : ItemsRel src s items v stop) :
    items.values.val.length = v.values.length := by
  have same : s.nodes.val.take s.nodes.len.val = s.nodes.val := by
    change s.nodes.val.take s.nodes.val.length = s.nodes.val
    rw [List.take_length]
  exact (resolveItems_children (s := s) (parent := s.nodes.len) (items := items)
    (src := src) (v := v) (by rw [same]; exact h.2)).2.2.1

end full

namespace driver.groups_join

private theorem join_loop_spec (a b : alloc.vec.Vec full.NodeId) (i : Usize)
    (room : a.val.length + (b.val.length - i.val) ≤ Usize.max) :
    join_loop a b i ⦃ out => out.val = a.val ++ b.val.drop i.val ⦄ := by
  unfold join_loop
  dsimp only
  split
  · have hi : i.val < b.val.length := by scalar_tac
    have space := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hi)) room
    step as ⟨x, hx⟩
    step with alloc.vec.Vec.push_spec a x space as ⟨values, eq⟩
    step as ⟨j, hj⟩
    have room' : values.val.length + (b.val.length - j.val) ≤ Usize.max := by
      rw [eq, List.length_append, List.length_singleton]
      scalar_tac
    apply WP.spec_mono (join_loop_spec values b j room')
    intro out ids
    rw [ids, List.drop_eq_getElem_cons hi, ← hx]
    simp [eq, hj]
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by b.val.length - i.val
decreasing_by scalar_decr_tac

theorem join_spec {src : Source} {s : full.Parser} {a b : full.Items}
    {xs ys : Initial.Items Full.Node} (left : full.ItemsRel src s a xs a.span.stop.val)
    (right : full.ItemsRel src s b ys b.span.stop.val)
    (fit : xs.values.length ≤ a.span.stop.val)
    (room : ys.values.length + a.span.stop.val ≤ b.span.stop.val)
    (order : a.span.stop.val ≤ b.span.stop.val) :
    join a b ⦃ out => full.ItemsRel src s out
      ⟨⟨xs.span.start, ys.span.stop⟩, xs.values ++ ys.values, false⟩ b.span.stop.val ⦄ := by
  have capacity : a.values.val.length + (b.values.val.length - (0#usize).val) ≤
      Usize.max := by
    change a.values.val.length + (b.values.val.length - 0) ≤ Usize.max
    rw [left.length, right.length, Nat.sub_zero, Nat.add_comm]
    have bound : b.span.stop.val ≤ Usize.max := by scalar_tac
    exact (Nat.le_trans (Nat.add_le_add_left fit _) room).trans bound
  unfold join
  step with join_loop_spec a.values b.values 0#usize capacity as ⟨values, ids⟩
  let out : full.Items := ⟨⟨a.span.start, b.span.stop⟩, values, false⟩
  have merged : full.Resolved src s values.val (xs.values ++ ys.values) := by
    have l := left.resolved
    have r := right.resolved
    unfold full.Resolved full.resolveMany at l r ⊢
    simp [ids, List.mapM_append, l, r]
  rw [left.span, right.span]
  exact merged.toItems (items := out) (left.bounds.1.trans order) right.bounds.2

end driver.groups_join
end seedbed_typescript.parser
