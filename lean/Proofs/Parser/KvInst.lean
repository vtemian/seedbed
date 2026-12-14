import Proofs.Parser.KvBase
import Proofs.Parser.ElemAdv
import Proofs.Parser.ListRule
import Proofs.Parser.ListLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def MeansO (l : View) : Option tree.NodeId → Option Spec.Node → Prop
  | none, none => True
  | some i, some n => Means l i n
  | _, _ => False

theorem MeansO.grow {l l' : View} {o : Option tree.NodeId} {n : Option Spec.Node} (h : MeansO l o n)
    (hp : l.Sub l') : MeansO l' o n := by
  cases o <;> cases n <;> simp only [MeansO] at h ⊢
  exact Means.grow h hp

theorem Means.lt {l : View} {id : tree.NodeId} {v : Spec.Node} (h : Means l id v) :
    id.val < l.nodes.length :=
  MeansAll.lt (MeansAll.single h) id (List.mem_singleton_self id)

theorem MeansO.lt {l : View} {o : Option tree.NodeId} {n : Option Spec.Node} (h : MeansO l o n) :
    ∀ k, o = some k → k.val < l.nodes.length := by
  intro k hk
  subst hk
  cases n with
  | none => exact absurd h (by simp [MeansO])
  | some n => exact Means.lt h

def MeansOAll (l : View) (ids : List (Option tree.NodeId)) (vs : List (Option Spec.Node)) : Prop :=
  ∃ K, ∀ K', K ≤ K' → ids.mapM (fun o => o.mapM (meaning l K')) = some vs

theorem MeansOAll.grow {l l' : View} {ids : List (Option tree.NodeId)} {vs : List (Option Spec.Node)}
    (h : MeansOAll l ids vs) (hp : l.Sub l') : MeansOAll l' ids vs := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun K' hK' => listMapM_le (fun o => optionMapM_le (fun a => meaning_le_gen hp K K' hK' a) o) ids vs
    (hK K (Nat.le_refl _))⟩

theorem MeansOAll.nil (l : View) : MeansOAll l [] [] := ⟨0, fun _ _ => rfl⟩

theorem MeansOAll.lt {l : View} {ids : List (Option tree.NodeId)} {vs : List (Option Spec.Node)}
    (h : MeansOAll l ids vs) : ∀ o ∈ ids, ∀ k, o = some k → k.val < l.nodes.length := by
  obtain ⟨K, hK⟩ := h
  have h1 := hK (K + 1) (by scalar_tac)
  clear hK
  induction ids generalizing vs with
  | nil => intro o ho; simp at ho
  | cons a rest ih =>
    intro o ho k hk
    simp only [List.mapM_cons] at h1
    cases hm : a.mapM (meaning l (K + 1)) with
    | none => simp [hm] at h1
    | some v =>
      simp only [hm] at h1
      cases hr : rest.mapM (fun o => o.mapM (meaning l (K + 1))) with
      | none => simp [hr] at h1
      | some vs' =>
        rcases List.mem_cons.mp ho with rfl | hmem
        · subst hk
          unfold Option.mapM at hm
          cases hn : meaning l (K + 1) k with
          | none => simp [hn] at hm
          | some w =>
            unfold meaning at hn
            cases hq : l.nodes[k.val]? with
            | none => simp [hq] at hn
            | some n => exact (List.getElem?_eq_some_iff.mp hq).1
        · exact ih hr o hmem k hk

instance : Hitty (Option tree.NodeId × tree.NodeId) where
  bound t n _ _ := (∀ k, t.1 = some k → k.val < n) ∧ t.2.val < n
  shift := fun h _ => h
  mean t v l := ∃ ko vn, v = .pair ko vn ∧ MeansO l t.1 ko ∧ Means l t.2 vn
  grow := fun ⟨ko, vn, hv, h1, h2⟩ hs => ⟨ko, vn, hv, h1.grow hs, h2.grow hs⟩

instance : Hitty (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId) where
  bound t n _ _ := (∀ o ∈ t.1.val, ∀ k, o = some k → k.val < n) ∧ ∀ i ∈ t.2.val, i.val < n
  shift := fun h _ => h
  mean t v l := ∃ ks vs, v = .pairs ks vs ∧ MeansOAll l t.1.val ks ∧ MeansAll l t.2.val vs
  grow := fun ⟨ks, vs, hv, h1, h2⟩ hs => ⟨ks, vs, hv, h1.grow hs, h2.grow hs⟩

end seedbed_python.parser
