import Proofs.TypeScript.Tree.Stack
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.tree.walk.Walk

open children Spec.TypeScript seedbed_typescript.parser

theorem enter_spec {src : Source} {a : Arena} {p : NodeId} {v : Initial.Node}
    (h : Means src a p v) (w : Walk) (hw : Fits w) (hmax : w.live.val < Usize.max) :
    enter w p ⦃ r out => r = .Enter p ∧ out.start = w.start ∧ Fits out ∧
      ∃ c, frames out = c :: frames w ∧ c.parent = p ∧ Children.Cursor src a c v.kind.children ⦄ := by
  unfold enter
  step with Children.children_of_spec h as ⟨c, hc, hv⟩
  unfold Fits at hw
  split
  · step as ⟨pair, _, hb⟩
    obtain ⟨_, back⟩ := pair
    simp only at hb
    subst hb
    step as ⟨i, hi⟩
    refine ⟨?_, c, ?_, hc, hv⟩
    · simp [Fits]
      scalar_tac
    · simp only [frames, hi, alloc.vec.Vec.set_val_eq]
      rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _),
        List.getElem?_set_self (by scalar_tac)]
      simp
  · have he : w.live.val = w.path.val.length := by scalar_tac
    step as ⟨path, hp⟩
    step as ⟨i, hi⟩
    exact ⟨by simp [Fits, hp, hi, he], c, by simp [frames, hp, hi, he], hc, hv⟩

end seedbed_typescript.tree.walk.Walk
