import Proofs.CheckFutureNode
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def Mk (m m' : List Bool) (ids : List tree.NodeId) : Prop :=
  m'.length = m.length ∧
    ∀ i, m'[i]? = (m[i]?).map (fun b => b || ids.any (fun c => c.val == i))

theorem Mk.refl (m : List Bool) : Mk m m [] := by
  refine ⟨rfl, fun i => ?_⟩
  cases m[i]? <;> simp

theorem Mk.trans {m m1 m2 : List Bool} {a b : List tree.NodeId} (h1 : Mk m m1 a)
    (h2 : Mk m1 m2 b) : Mk m m2 (a ++ b) := by
  obtain ⟨l1, e1⟩ := h1
  obtain ⟨l2, e2⟩ := h2
  refine ⟨l2.trans l1, fun i => ?_⟩
  rw [e2 i, e1 i]
  cases m[i]? <;> simp [List.any_append, Bool.or_assoc]

theorem Mk.mono {m m' : List Bool} {ids : List tree.NodeId} (h : Mk m m' ids) (i : Nat)
    (hi : m[i]? = some true) : m'[i]? = some true := by
  rw [h.2 i, hi]
  simp

theorem Mk.mem {m m' : List Bool} {ids : List tree.NodeId} (h : Mk m m' ids) (c : tree.NodeId)
    (hc : c ∈ ids) (hl : c.val < m.length) : m'[c.val]? = some true := by
  rw [h.2 c.val, List.getElem?_eq_getElem hl]
  have : ids.any (fun x => x.val == c.val) = true := by
    rw [List.any_eq_true]
    exact ⟨c, hc, by simp⟩
  simp [this]

theorem Mk.congr {m m' : List Bool} {a b : List tree.NodeId}
    (h : Mk m m' a) (hab : ∀ i, a.any (fun c => c.val == i) = b.any (fun c => c.val == i)) :
    Mk m m' b := by
  refine ⟨h.1, fun i => ?_⟩
  rw [h.2 i, hab i]

theorem mark_eq (h32 : U32.max < Usize.max) (marks : Slice Bool) (id : tree.NodeId) :
    check.mark marks id ⦃ m => Mk marks.val m.val [id] ⦄ := by
  unfold check.mark
  step with widen_spec h32 as ⟨index, hi⟩
  split
  next hlt =>
    have hlt' : index.val < marks.val.length := by
      have := Slice.len_val marks
      scalar_tac
    step as ⟨m1, hm1⟩
    subst hm1
    refine ⟨by simp, fun j => ?_⟩
    simp only [List.any_cons, List.any_nil, Bool.or_false, ← hi]
    rw [Slice.set_val_eq, List.getElem?_set]
    by_cases hj : index.val = j
    · subst hj
      simp [hlt']
    · cases marks.val[j]? <;> simp [hj]
  next hge =>
    simp only [WP.spec_ok]
    refine ⟨rfl, fun j => ?_⟩
    have hge' : marks.val.length ≤ index.val := by
      have := Slice.len_val marks
      scalar_tac
    simp only [List.any_cons, List.any_nil, Bool.or_false, ← hi]
    by_cases hj : index.val = j
    · subst hj
      simp [List.getElem?_eq_none hge']
    · cases marks.val[j]? <;> simp [hj]

theorem mark_optional_eq (h32 : U32.max < Usize.max) (marks : Slice Bool) (id : Option tree.NodeId) :
    check.mark_optional marks id ⦃ m => Mk marks.val m.val (id.toList) ⦄ := by
  unfold check.mark_optional
  cases id with
  | none => simpa using Mk.refl marks.val
  | some node =>
    step with mark_eq h32 as ⟨m1, hm1⟩
    simpa using hm1

theorem mark_list_loop_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (list : tree.NodeList)
    (ids : List tree.NodeId) (hs : slice arena.lists.val list.start.val list.len.val = some ids) :
    ∀ (n : Nat) (marks : Slice Bool) (off : Usize), list.len.val - off.val = n →
    off.val ≤ list.len.val →
    check.mark_list_loop arena marks list off ⦃ m => Mk marks.val m.val (ids.drop off.val) ⦄ := by
  obtain ⟨hlen, -, -⟩ := slice_some hs
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro marks off hn ho
  unfold check.mark_list_loop
  step with widen_spec h32 as ⟨i, hi⟩
  split
  next hlt =>
    have hlt' : off.val < ids.length := by scalar_tac
    step with list_item_eq h32 arena list off ids hs as ⟨o, hoo⟩
    have hid : ids[off.val]? = some ids[off.val] := List.getElem?_eq_getElem hlt'
    rw [hoo, hid]
    dsimp only
    step with mark_eq h32 as ⟨m1, hm1⟩
    step as ⟨off1, hoff1⟩
    step with ih _ (by scalar_tac) m1 off1 rfl (by scalar_tac) as ⟨m2, hm2⟩
    have hd : ids.drop off.val = ids[off.val] :: ids.drop (off.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt']
    rw [hd]
    rw [hoff1] at hm2
    have := Mk.trans hm1 hm2
    simpa using this
  next hge =>
    have : ids.length ≤ off.val := by scalar_tac
    simp only [WP.spec_ok, List.drop_eq_nil_of_le this]
    exact Mk.refl _

theorem mark_list_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (marks : Slice Bool)
    (list : tree.NodeList) (ids : List tree.NodeId)
    (hs : slice arena.lists.val list.start.val list.len.val = some ids) :
    check.mark_list arena marks list ⦃ m => Mk marks.val m.val ids ⦄ := by
  unfold check.mark_list
  step with mark_list_loop_eq h32 arena list ids hs _ marks 0#usize rfl (by simp) as ⟨m, hm⟩
  simpa using hm

end seedbed_python.checkpass
