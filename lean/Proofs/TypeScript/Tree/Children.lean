import Proofs.TypeScript.Parser.Meaning
import Proofs.TypeScript.Tree.Slot
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.tree.children.Children

open Spec.TypeScript seedbed_typescript.parser

def remaining : List (List NodeId) → Nat → List NodeId
  | [], _ => []
  | ids :: rest, index => ids.drop index ++ rest.flatten

private theorem remaining_start (gs : List (List NodeId)) : remaining gs 0 = gs.flatten := by
  cases gs <;> simp [remaining]

def Cursor (src : Source) (a : Arena) (c : Children) (xs : List Initial.Node) : Prop :=
  ∃ n, a.nodes.val[c.parent.val]? = some n ∧
    (remaining ((groups n.kind).drop c.field.val) c.index.val).mapM
      (resolve (decode src (a.nodes.val.take c.parent.val))) = some xs

def Advance (src : Source) (a : Arena) (p : NodeId) (xs : List Initial.Node)
    (r : core.result.Result (Option NodeId) WalkError) (c : Children) : Prop :=
  c.parent = p ∧ match xs with
    | [] => r = .Ok none ∧ Cursor src a c []
    | x :: rest => ∃ j, r = .Ok (some j) ∧ j.val < p.val ∧ Means src a j x ∧ Cursor src a c rest

theorem children_of_spec {src : Source} {a : Arena} {p : NodeId} {v : Initial.Node}
    (h : Means src a p v) :
    Children.of p ⦃ c => c.parent = p ∧ Cursor src a c v.kind.children ⦄ := by
  obtain ⟨n, hn, hd⟩ := h.lookup
  unfold decodeNode at hd
  split at hd
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
    unfold Children.of
    rw [WP.spec_ok]
    refine ⟨rfl, n, hn, ?_⟩
    simpa [remaining_start, Initial.Node.kind] using decoded_groups hk
  · contradiction

private theorem loop_spec {src : Source} {a : Arena} {p : NodeId} {n : Node}
    {xs : List Initial.Node} (hn : a.nodes.val[p.val]? = some n)
    (gs : List (List NodeId)) (f : U8) (i : Usize) (hg : (groups n.kind).drop f.val = gs)
    (h : (remaining gs i.val).mapM (resolve (decode src (a.nodes.val.take p.val))) = some xs) :
    next_loop i p f n ⦃ r j g k => Advance src a p xs r ⟨j, g, k⟩ ⦄ := by
  induction gs generalizing f i with
  | nil =>
    simp [remaining] at h
    subst xs
    unfold next_loop
    rw [slot_eq, hg]
    simp only [slotAt, Std.bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, n, hn, by simp [hg, remaining]⟩
  | cons ids gs ih =>
    unfold next_loop
    rw [slot_eq, hg]
    cases he : ids[i.val]? with
    | none =>
      have hl := List.getElem?_eq_none_iff.mp he
      have hf : f.val < (groups n.kind).length := by
        apply Nat.lt_of_not_ge
        intro hge
        rw [List.drop_eq_nil_of_le hge] at hg
        contradiction
      have hb := field_bound n.kind
      simp only [slotAt, he, Std.bind_ok]
      step as ⟨f', hf'⟩
      apply ih f' 0#usize
      · rw [hf', ← List.tail_drop, hg]
        rfl
      · rw [show (0#usize).val = 0 by rfl, remaining_start]
        simpa [remaining, List.drop_eq_nil_of_le hl] using h
    | some j =>
      obtain ⟨hlt, hj⟩ := List.getElem?_eq_some_iff.mp he
      have hb := index_bound (k := n.kind) (ids := ids)
        (List.mem_of_mem_drop (i := f.val) (by rw [hg]; simp))
      rw [remaining, List.drop_eq_getElem_cons hlt, hj, List.cons_append, List.mapM_cons] at h
      simp [Option.bind_eq_some_iff, -List.mapM_append] at h
      obtain ⟨x, hx, tail, ht, rfl⟩ := h
      obtain ⟨hjp, hm⟩ := resolve_child hx
      have hlt' : ¬ j ≥ p := by scalar_tac
      simp only [slotAt, he, Std.bind_ok, ite_eq_right hlt']
      step as ⟨i', hi⟩
      refine ⟨rfl, j, rfl, hjp, hm, n, hn, ?_⟩
      simpa [hg, hi, remaining] using ht

theorem children_next_spec {src : Source} {a : Arena} {c : Children} {xs : List Initial.Node}
    (h : Cursor src a c xs) :
    Children.next c a ⦃ r out => Advance src a c.parent xs r out ⦄ := by
  obtain ⟨n, hn, hx⟩ := h
  unfold Children.next
  step as ⟨o, ho⟩
  rw [ho, hn]
  step with loop_spec hn _ c.field c.index rfl hx
  assumption

end seedbed_typescript.tree.children.Children
