import Proofs.Parser.Raise
import Proofs.Parser.LambdaParamStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem arg_means_ann (l : View) (id a : tree.NodeId) (arg range : text.TextRange) (av : Spec.Node)
    (hid : id.val = l.nodes.length) (h : Means l a av) :
    Means (l.push ⟨.Arg ⟨arg, some a, none⟩, range⟩) id (.arg (some av) (specSpan range)) := by
  obtain ⟨k, hk⟩ := h
  have h1 := meaning_le (View.Sub.push l ⟨.Arg ⟨arg, some a, none⟩, range⟩) k a av hk
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  simp only [View.push] at h1
  simp [h1]

theorem add_annotated_arg_spec (toks : alloc.vec.Vec token.Token) (s : Parser)
    (pos e : Usize) (ann : Option tree.NodeId) (hg : Good toks s) (hr : Room toks)
    (hlt : pos.val < e.val) (he : e.val ≤ toks.val.length) :
    action.add_annotated_arg s pos ann e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id nm, r = .Ok (some ⟨id, e⟩) ∧
        id.val = s.arena.nodes.val.length ∧ ∃ h1 : pos.val < toks.val.length,
        ∃ h2 : e.val - 1 < toks.val.length,
        viewOf s' = (viewOf s).push ⟨.Arg ⟨nm, ann, none⟩, ⟨(toks.val[pos.val]).range.start,
          (toks.val[e.val - 1]).range.«end»⟩⟩) ⦄ := by
  unfold action.add_annotated_arg
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; scalar_tac
  step as ⟨i, hi⟩
  step with node_range_exact s pos i hpl hi as ⟨nm, hnm⟩
  step with finish_range toks s (.Arg ⟨nm, ann, none⟩) pos e hg hr hlt he as ⟨r, s', f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hv⟩
  · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hlen⟩⟩
  · exact ⟨f1, f2, f3, Or.inr ⟨id, nm, rfl, hid, h1, h2, hv⟩⟩

end seedbed_python.parser
