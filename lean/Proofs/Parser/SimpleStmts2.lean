import Proofs.Parser.SimpleStmts1
import Proofs.Parser.Gather4
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem optional_semi (s : Parser) (e : Usize) :
    optional s e .Semi ⦃ q =>
      (q.val = e.val + 1 ∧ ∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Semi) ∨
      (q = e ∧ ¬ ∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Semi) ⦄ := by
  unfold optional
  step with at_kind_spec s e .Semi (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    step as ⟨i, hi⟩
    left
    exact ⟨hi, hbb.mp hb⟩
  · rename_i hb
    simp only [WP.spec_ok, true_and]
    right
    exact fun h => hb (hbb.mpr h)

theorem optional_semi_post (toks : alloc.vec.Vec token.Token) (s : Parser) (he : EndsEof toks)
    (ht : s.tokens = toks) (e e2 : Usize) (hse : SolidEnd toks e.val) (hel : e.val ≤ toks.val.length)
    (h : (e2.val = e.val + 1 ∧ ∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Semi) ∨
      (e2 = e ∧ ¬∃ h : e.val < s.tokens.val.length, (s.tokens.val[e.val]).kind = .Semi)) :
    SolidEnd toks e2.val ∧ e2.val ≤ toks.val.length ∧ e.val ≤ e2.val ∧
      ((Spec.kindAt (specToks toks) e.val = some .Semi ∧ e2.val = e.val + 1) ∨
        (Spec.kindAt (specToks toks) e.val ≠ some .Semi ∧ e2 = e)) := by
  rcases h with ⟨h1, hlt, hk⟩ | ⟨h1, hn⟩
  · have hk' := kindAt_of_at toks s e.val .Semi ht hlt hk
    have hnx := next_lt_at he ht hlt hk (by simp)
    have hidx : e2.val - 1 = e.val := by scalar_tac
    subst ht
    refine ⟨⟨by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac, by scalar_tac, Or.inl ⟨hk', h1⟩⟩
    simp only [hidx, hk, Spec.isLayoutKind]
  · have h1v : e2.val = e.val := by rw [h1]
    refine ⟨by rw [h1v]; exact hse, by rw [h1v]; exact hel, by rw [h1v], Or.inr ⟨?_, h1⟩⟩
    exact kindAt_of_not_at toks s e.val .Semi ht hn

theorem means_lt {vw : View} {id : tree.NodeId} {n : Spec.Node} (h : Means vw id n) :
    id.val < vw.nodes.length := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => simp [meaning] at hk
  | succ k =>
    simp only [meaning] at hk
    cases hn : vw.nodes[id.val]? with
    | none => simp [hn] at hk
    | some _ => exact (List.getElem?_eq_some_iff.mp hn).1

theorem collects_lt {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : Collects vw ids acc) : ∀ id ∈ ids, id.val < vw.nodes.length := by
  induction h with
  | nil => simp
  | cons hm _ ih =>
    intro id hid
    rcases List.mem_cons.mp hid with rfl | hid
    · exact means_lt hm
    · exact ih id hid

theorem meansAll_cons {vw : View} {first : tree.NodeId} {a : Spec.Node} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (hf : Means vw first a) (h : Collects vw ids acc) :
    MeansAll vw (first :: ids) (a :: Spec.seconds acc) := by
  obtain ⟨K1, h1⟩ := MeansAll.single hf
  obtain ⟨K2, h2⟩ := h.mapM
  refine ⟨max K1 K2, fun K' hK' => ?_⟩
  have a1 := h1 K' (Nat.le_trans (Nat.le_max_left _ _) hK')
  have a2 := h2 K' (Nat.le_trans (Nat.le_max_right _ _) hK')
  simp only [List.mapM_cons, List.mapM_nil] at a1 ⊢
  simp only [a2]
  cases hm : meaning vw K' first with
  | none => simp [hm] at a1
  | some x =>
    simp only [hm] at a1
    simp at a1
    simp [a1]

end seedbed_python.parser
