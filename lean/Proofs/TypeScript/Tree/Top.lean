import Proofs.TypeScript.Tree.Stack
open Aeneas Aeneas.Std

namespace seedbed_typescript.tree.walk.Walk

open children Spec.TypeScript seedbed_typescript.parser

theorem top_spec {w : Walk} {c : Children} {cs : List Children} {i : Usize}
    (hv : Fits w) (hf : frames w = c :: cs) (hi : i.val + 1 = w.live.val) :
    i.val < w.path.val.length ∧ w.path.val[i.val]? = some c ∧
    Fits {w with live := i} ∧ frames {w with live := i} = cs ∧
    ∀ d : Children, Fits {w with path := w.path.set i d} ∧
      frames {w with path := w.path.set i d} = d :: cs := by
  have hb : i.val < w.path.val.length := hi.le.trans hv
  rw [frames, ← hi, List.take_add_one, List.getElem?_eq_getElem hb, List.reverse_append] at hf
  obtain ⟨hc, hcs⟩ := List.cons.inj hf
  refine ⟨hb, by rw [List.getElem?_eq_getElem hb, hc], hb.le, hcs, ?_⟩
  intro d
  refine ⟨by simpa [Fits] using hv, ?_⟩
  simp only [frames, ← hi, alloc.vec.Vec.set_val_eq]
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self hb,
    List.reverse_append]
  exact congrArg (d :: ·) hcs

end seedbed_typescript.tree.walk.Walk
