import Proofs.CheckComplexMark
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem fwd_mv {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {value : tree.NodeId}
    {n : Spec.Node} (hn : v.nodes[id.val]? = some nd) (hk : nd.kind = .Pattern (.MatchValue value))
    (h : meaning v (k + 1) id = some n) :
    ∃ vn, meaning v k value = some vn ∧ n = .matchValue vn (specSpan nd.range) := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp [Option.map_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1, h2.symm⟩

theorem bwd_mv {v : View} {vn : Spec.Node} {sp : Spec.Span} {k : Nat} {id : tree.NodeId}
    (h : meaning v (k + 1) id = some (.matchValue vn sp)) :
    ∃ nd value, v.nodes[id.val]? = some nd ∧ nd.kind = .Pattern (.MatchValue value) := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    exact ⟨_, _, rfl, rfl⟩

theorem fwd_mm {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {ks ps : tree.NodeList}
    {r : Option text.TextRange} {n : Spec.Node} (hn : v.nodes[id.val]? = some nd)
    (hk : nd.kind = .Pattern (.MatchMapping ks ps r)) (h : meaning v (k + 1) id = some n) :
    ∃ ids As, slice v.lists ks.start.val ks.len.val = some ids ∧ ids.mapM (meaning v k) = some As ∧
      ∃ Ps, n = .matchMapping As Ps (r.map specSpan) (specSpan nd.range) := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨As, ⟨ids, h1, h2⟩, Ps, h3, h4⟩ := h
  exact ⟨ids, As, h1, h2, Ps, h4.symm⟩

theorem bwd_mm {v : View} {As Ps : List Spec.Node} {r : Option Spec.Span} {sp : Spec.Span} {k : Nat}
    {id : tree.NodeId} (h : meaning v (k + 1) id = some (.matchMapping As Ps r sp)) :
    ∃ nd ks ps rr, v.nodes[id.val]? = some nd ∧ nd.kind = .Pattern (.MatchMapping ks ps rr) := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff] at h
    exact ⟨_, _, _, _, rfl, rfl⟩

theorem selfBad_false {v : View} {src : List Nat} {k : Nat} {id : tree.NodeId} {nd : tree.Node}
    {n : Spec.Node} (hm : meaning v (k + 1) id = some n) (hn : v.nodes[id.val]? = some nd)
    (hP : ∀ value, nd.kind ≠ .Pattern (.MatchValue value))
    (hM : ∀ ks ps r, nd.kind ≠ .Pattern (.MatchMapping ks ps r)) : selfBad src n = false := by
  cases n <;> simp [selfBad]
  · obtain ⟨nd', value, hn', hk'⟩ := bwd_mv hm
    rw [hn] at hn'
    cases hn'
    exact absurd hk' (hP value)
  · obtain ⟨nd', ks, ps, rr, hn', hk'⟩ := bwd_mm hm
    rw [hn] at hn'
    cases hn'
    exact absurd hk' (hM ks ps rr)

theorem kind_at_index_eq (arena : tree.Tree) (index : Usize) :
    check.kind_at_index arena index ⦃ o => o = (arena.nodes.val[index.val]?).map (·.kind) ⦄ := by
  unfold check.kind_at_index
  dsimp only
  split
  next hlt =>
    have hlt' : index.val < arena.nodes.val.length := by simpa using hlt
    step as ⟨nd, hnd⟩
    simp [hnd, List.getElem?_eq_getElem hlt']
  next hge =>
    have hge' : arena.nodes.val.length ≤ index.val := by simpa using hge
    simp [List.getElem?_eq_none hge']

end seedbed_python.checkpass
