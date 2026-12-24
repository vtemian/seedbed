import Proofs.TypeScript.Parser.Post

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def ItemsRel (src : Source) (t : Parser) (items : tree.Items) (v : Initial.Items Node) : Prop :=
  decodeItems src (decode src t.arena.nodes.val) items = some v

abbrev Resolved (src : Source) (a : tree.Arena) (ids : List tree.NodeId) (vs : List Node) : Prop :=
  ids.mapM (resolve (decode src a.nodes.val)) = some vs

theorem Resolved.grow {src : Source} {a b : tree.Arena} {ids : List tree.NodeId} {vs : List Node}
    (h : Resolved src a ids vs) (ha : a.nodes.val <+: b.nodes.val) : Resolved src b ids vs := by
  unfold Resolved at h ⊢
  induction ids generalizing vs with
  | nil => exact h
  | cons i ids ih =>
    rw [List.mapM_cons] at h ⊢
    cases hi : resolve (decode src a.nodes.val) i with
    | none => simp [hi] at h
    | some v =>
      have hv : Means src a i v := hi
      rw [resolve_prefix src ha hv.lt, hi]
      cases ht : ids.mapM (resolve (decode src a.nodes.val)) with
      | none => simp [hi, ht] at h
      | some rest =>
        simp [hi, ht] at h
        simpa [ih ht] using h

theorem Resolved.push {src : Source} {a : tree.Arena} {ids : List tree.NodeId} {vs : List Node}
    {id : tree.NodeId} {v : Node} (h : Resolved src a ids vs) (hv : Means src a id v) :
    Resolved src a (ids ++ [id]) (vs ++ [v]) := by
  unfold Resolved at h ⊢
  unfold Means at hv
  simp [List.mapM_append, h, hv]

theorem ItemsRel.grow {src : Source} {s t : Parser} {items : tree.Items} {v : Initial.Items Node}
    (h : ItemsRel src s items v) (ha : s.arena.nodes.val <+: t.arena.nodes.val) :
    ItemsRel src t items v := by
  unfold ItemsRel decodeItems at h ⊢
  split at h
  next hs =>
    obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ite_eq_left hs, Resolved.grow hv ha]
    rfl
  · contradiction

end seedbed_typescript.parser
