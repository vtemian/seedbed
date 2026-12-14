import Proofs.Parser.FstringFieldHelpers
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def Spanned : Spec.Node → Prop
  | .name _ _ => True
  | .ext _ _ _ => True
  | .constant _ _ => True
  | _ => False

theorem means_start_name {v : View} {k : Nat} {id : tree.NodeId} {sp : Spec.Span}
    (c : Spec.ExprContext) (h : meaning v k id = some (.name c sp)) :
    ∃ nd, v.nodes[id.val]? = some nd ∧ sp.start = nd.range.start.val := by
  cases k with
  | zero => simp [meaning] at h
  | succ k =>
    rw [meaning] at h
    split at h
    · simp at h
    · rename_i nd hv
      refine ⟨nd, hv, ?_⟩
      rcases nd with ⟨kind, range⟩
      dsimp only at h ⊢
      split at h <;> simp [specSpan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      first | done | (obtain ⟨_, rfl⟩ := h; rfl)

theorem means_start_ext {v : View} {k : Nat} {id : tree.NodeId} {sp : Spec.Span}
    (nm : String) (vs : List Spec.Node) (h : meaning v k id = some (.ext nm vs sp)) :
    ∃ nd, v.nodes[id.val]? = some nd ∧ sp.start = nd.range.start.val := by
  cases k with
  | zero => simp [meaning] at h
  | succ k =>
    rw [meaning] at h
    split at h
    · simp at h
    · rename_i nd hv
      refine ⟨nd, hv, ?_⟩
      rcases nd with ⟨kind, range⟩
      dsimp only at h ⊢
      split at h <;> simp [specSpan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h <;>
      first | done | (rcases h with rfl) | (rcases h with ⟨_, rfl⟩) | (rcases h with ⟨_, _, rfl⟩) | (rcases h with ⟨_, _, _, rfl⟩) | (rcases h with ⟨_, _, _, _, rfl⟩; rfl) | (rcases h with ⟨_, _, _, _, _, rfl⟩) | (rcases h with ⟨_, _, _, _, _, _, rfl⟩; rfl) | (rcases h with ⟨_, _, _, _, _, _, _, rfl⟩) | (rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl)

theorem means_start_constant {v : View} {k : Nat} {id : tree.NodeId} {sp : Spec.Span}
    (c : Spec.Constant) (h : meaning v k id = some (.constant c sp)) :
    ∃ nd, v.nodes[id.val]? = some nd ∧ sp.start = nd.range.start.val := by
  cases k with
  | zero => simp [meaning] at h
  | succ k =>
    rw [meaning] at h
    split at h
    · simp at h
    · rename_i nd hv
      refine ⟨nd, hv, ?_⟩
      rcases nd with ⟨kind, range⟩
      dsimp only at h ⊢
      split at h <;> simp [specSpan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h 
      first | done | (obtain ⟨_, _, rfl⟩ := h; rfl)

theorem means_start {v : View} {id : tree.NodeId} {n : Spec.Node} (h : Means v id n) (hn : Spanned n) :
    ∃ nd, v.nodes[id.val]? = some nd ∧ n.start = nd.range.start.val := by
  obtain ⟨k, hk⟩ := h
  match n, hk, hn with
  | .name c sp, hk, _ => exact means_start_name c hk
  | .ext nm vs sp, hk, _ => exact means_start_ext nm vs hk
  | .constant c sp, hk, _ => exact means_start_constant c hk

theorem node_start_eq (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) (n : Spec.Node)
    (h : Means (viewOf s) id n) (hn : Spanned n) :
    action.node_start s id ⦃ r => r.val = n.start ⦄ := by
  obtain ⟨nd, hnd, hs⟩ := means_start h hn
  unfold action.node_start
  step with widen_spec h32 as ⟨index, hi⟩
  have hlt : id.val < s.arena.nodes.val.length := by
    have := List.getElem?_eq_some_iff.mp hnd
    exact this.1
  split
  · rename_i hge
    scalar_tac
  · step as ⟨x, hx⟩
    have hv : s.arena.nodes.val[id.val]? = some nd := hnd
    rw [List.getElem?_eq_getElem (by scalar_tac)] at hv
    simp only [Option.some.injEq] at hv
    simp only [hs]
    have hxn : x = nd := by
      rw [hx]
      simp only [hi]
      exact hv
    rw [hxn]

end seedbed_python.parser
