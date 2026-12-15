import Proofs.CheckComplexMarked
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def Mono (a b : List Bool) : Prop :=
  b.length = a.length ∧ ∀ i : Nat, a[i]? = some true → b[i]? = some true

def RS (v : View) (root : tree.NodeId) (m : List Bool) : Prop :=
  ∀ i : Nat, m[i]? = some true → ∃ id : tree.NodeId, id.val = i ∧ Rch v root id

theorem Mono.refl (a : List Bool) : Mono a a := ⟨rfl, fun _ h => h⟩

theorem Mono.trans {a b c : List Bool} (h1 : Mono a b) (h2 : Mono b c) : Mono a c :=
  ⟨h2.1.trans h1.1, fun i hi => h2.2 i (h1.2 i hi)⟩

theorem Mk.mono' {m m' : List Bool} {ids : List tree.NodeId} (h : Mk m m' ids) : Mono m m' :=
  ⟨h.1, fun i hi => h.mono i hi⟩

theorem self_iff {v : View} {src : List Nat} {k : Nat} {id : tree.NodeId} {n : Spec.Node}
    (hm : meaning v k id = some n) : Self v src id ↔ selfBad src n = true := by
  constructor
  · rintro ⟨k', n', hn', hs⟩
    rw [meaning_unique v hm hn']
    exact hs
  · intro h
    exact ⟨k, n, hm, h⟩

theorem meaning_lt {v : View} {k : Nat} {c : tree.NodeId} {nc : Spec.Node}
    (h : meaning v k c = some nc) : c.val < v.nodes.length := by
  cases k with
  | zero => simp [meaning] at h
  | succ k0 =>
    cases hn : v.nodes[c.val]? with
    | none => simp [meaning, hn] at h
    | some nd => exact (List.getElem?_eq_some_iff.1 hn).1

theorem kids_lt {v : View} {k : Nat} {id : tree.NodeId} {n : Spec.Node}
    (hm : meaning v (k + 1) id = some n) : ∀ c ∈ kidsOf v id, c.val < v.nodes.length := by
  intro c hc
  obtain ⟨nc, hnc⟩ := (step_all v [] k id n hm).1 c hc
  exact meaning_lt hnc

theorem rs_step {v : View} {root id : tree.NodeId} {m m1 : List Bool}
    (hk : Mk m m1 (kidsOf v id)) (hr : Rch v root id) (hs : RS v root m) : RS v root m1 := by
  intro i hi
  rw [hk.2 i] at hi
  cases hmi : m[i]? with
  | none => simp [hmi] at hi
  | some b =>
    rw [hmi] at hi
    simp only [Option.map_some, Option.some.injEq, Bool.or_eq_true, List.any_eq_true,
      beq_iff_eq] at hi
    rcases hi with hb | ⟨c, hc, hci⟩
    · subst hb
      exact hs i hmi
    · exact ⟨c, hci, Relation.ReflTransGen.tail hr hc⟩

theorem node_ext {a b : tree.NodeId} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem count_mono : ∀ (a b : List Bool), b.length = a.length →
    (∀ i : Nat, a[i]? = some true → b[i]? = some true) →
    a.count true ≤ b.count true ∧ (a.count true = b.count true → a = b)
  | [], b, hl, _ => by
    cases b with
    | nil => simp
    | cons y ys => simp at hl
  | x :: xs, b, hl, hm => by
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have hl' : ys.length = xs.length := by simpa using hl
      have ih := count_mono xs ys hl' (fun i hi => by simpa using hm (i + 1) (by simpa using hi))
      have h0 := hm 0
      cases x <;> cases y <;> simp_all
      · scalar_tac

end seedbed_python.checkpass
