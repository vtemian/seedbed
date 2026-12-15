import Proofs.CheckComplexStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem visit_step (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (marks : Slice Bool) (index : Usize) (id : tree.NodeId) (hid : id.val = index.val)
    (hH : ∃ k n, meaning (treeView arena) k arena.root = some n)
    (hr : Rch (treeView arena) arena.root id) :
    check.visit_marked source arena marks index ⦃ ra =>
      Mk marks.val ra.2.val (kidsOf (treeView arena) id) ∧
      (∀ c ∈ kidsOf (treeView arena) id, c.val < arena.nodes.val.length) ∧
      (ra.1 = .Ok () → ¬ Self (treeView arena) (specSrc source) id) ∧
      (∀ e, ra.1 = .Err e → (∃ o, e = .InvalidSyntax o) ∧
        Self (treeView arena) (specSrc source) id) ⦄ := by
  obtain ⟨k, n, hmr⟩ := hH
  obtain ⟨k', n', hm'⟩ := rch_has _ hr k n hmr
  cases k' with
  | zero => simp [meaning] at hm'
  | succ k1 =>
    step with visit_marked_eq h32 source arena marks index id hid k1 n' hm' as ⟨ra, hk, hres⟩
    have hi := self_iff (src := specSrc source) hm'
    refine ⟨hk, kids_lt hm', fun h => ?_, fun e he => ?_⟩
    · intro hs
      exact (hres.1.mp h) (hi.mp hs)
    · refine ⟨hres.2 e he, hi.mpr ?_⟩
      by_contra hc
      have := hres.1.mpr hc
      rw [he] at this
      cases this

theorem count_marked_loop_eq (marks : Slice Bool) :
    ∀ (n : Nat) (count index : Usize), marks.val.length - index.val = n →
    index.val ≤ marks.val.length → count.val ≤ index.val →
    check.count_marked_loop marks count index ⦃ r =>
      r.val = count.val + (marks.val.drop index.val).count true ⦄ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro count index hn hi hc
  unfold check.count_marked_loop
  dsimp only
  split
  next hlt =>
    have hlt' : index.val < marks.val.length := by
      have := Slice.len_val marks
      scalar_tac
    step as ⟨b, hb⟩
    have hd : marks.val.drop index.val = marks.val[index.val] :: marks.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt']
    cases hbb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step with ih _ (by scalar_tac) count i1 rfl (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hd]
      have : marks.val[index.val] = false := by rw [hb] at hbb; exact hbb
      simp [this, hi1]
    · simp only [↓reduceIte]
      step as ⟨c1, hc1⟩
      step as ⟨i1, hi1⟩
      step with ih _ (by scalar_tac) c1 i1 rfl (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hd]
      have : marks.val[index.val] = true := by rw [hb] at hbb; exact hbb
      simp [this, hi1, hc1]
      scalar_tac
  next hge =>
    have : marks.val.length ≤ index.val := by
      have := Slice.len_val marks
      scalar_tac
    simp [List.drop_eq_nil_of_le this]

theorem count_marked_eq (marks : Slice Bool) :
    check.count_marked marks ⦃ r => r.val = marks.val.count true ⦄ := by
  unfold check.count_marked
  step with count_marked_loop_eq marks _ 0#usize 0#usize rfl (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

end seedbed_python.checkpass
