import Proofs.Parser.PatCallee
import Proofs.Parser.KvDict
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem present_nodes_loop_eq (items : Slice (Option tree.NodeId))
    (found : alloc.vec.Vec tree.NodeId) (index : Usize) (hf : found.val.length ≤ index.val) :
    pattern.present_nodes_loop items found index ⦃ v =>
      v.val = found.val ++ (items.val.drop index.val).filterMap id ⦄ := by
  unfold pattern.present_nodes_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : index.val < items.val.length := by scalar_tac
    step as ⟨item, hitem⟩
    have hd : items.val.drop index.val = items.val[index.val] :: items.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt']
    cases item with
    | none =>
      step as ⟨index1, hi1⟩
      step with present_nodes_loop_eq items found index1 (by scalar_tac) as ⟨v, hv⟩
      rw [hv, hd]
      simp [hi1, ← hitem]
    | some node =>
      step as ⟨found1, hf1⟩
      step as ⟨index1, hi1⟩
      step with present_nodes_loop_eq items found1 index1 (by simp [hf1, hi1]; scalar_tac) as ⟨v, hv⟩
      rw [hv, hd]
      simp [hf1, hi1, ← hitem]
  · step*
    have : items.val.length ≤ index.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by items.val.length - index.val
decreasing_by all_goals scalar_decr_tac

end seedbed_python.parser
