import Proofs.Parser.TokenAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem node_range_exact (s : Parser) (pos e : Usize) (h : pos.val < s.tokens.val.length)
    (he : e.val = pos.val + 1) :
    action.node_range s pos e ⦃ v => v = ⟨(s.tokens.val[pos.val]).range.start,
      (s.tokens.val[pos.val]).range.«end»⟩ ⦄ := by
  unfold action.node_range
  step with start_offset_exact s pos h as ⟨a, ha⟩
  step with end_offset_next s pos e h he as ⟨c, hc⟩
  subst_vars
  rfl

theorem add_name_exact (toks : alloc.vec.Vec token.Token) (s : Parser) (ctx : tree.ExprContext) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (h : pos.val < s.tokens.val.length) :
    action.add_name s ctx pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok id ∧
        id.val = s.arena.nodes.val.length ∧
        viewOf s' = (viewOf s).push ⟨.Expr (.Name (s.tokens.val[pos.val]).range ctx),
          (s.tokens.val[pos.val]).range⟩) ⦄ := by
  unfold action.add_name
  step as ⟨i, hi⟩
  step with node_range_exact s pos i h hi as ⟨c, hc⟩
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp⟩
  have hq := push_post toks s _ hg r t' hp
  rcases hp with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · exact ⟨hq.1, hq.2.1, Or.inl ⟨rfl, Or.inl hgt⟩⟩
  · refine ⟨hq.1, hq.2.1, Or.inr ⟨id, rfl, hid, ?_⟩⟩
    show treeView t' = _
    rw [hv, hc]
    rfl

theorem push_constant_exact (toks : alloc.vec.Vec token.Token) (s : Parser) (lit : tree.Literal) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (h : pos.val < s.tokens.val.length) :
    action.push_constant s lit pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id e, r = .Ok (some ⟨id, e⟩) ∧ e.val = pos.val + 1 ∧
        id.val = s.arena.nodes.val.length ∧
        viewOf s' = (viewOf s).push ⟨.Expr (.Constant lit none), lit.range⟩) ⦄ := by
  unfold action.push_constant
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp⟩
  have hq := push_post toks s _ hg r t' hp
  dsimp only [patternMark] at hq
  rcases hp with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · step*
    all_goals first
      | (simp_all [unbranch]; done)
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch, resErr, View.Big, viewOf, treeView])
  · step*
    all_goals first
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch])
      | (obtain rfl : val = id := by
           rw [‹cf = _›] at cf_post
           simp [unbranch] at cf_post
           exact cf_post.symm
         refine ⟨hq.1, hq.2.1, Or.inr ⟨val, i, r1_post, i_post, hid, ?_⟩⟩
         show treeView t' = _
         rw [hv]
         rfl)

theorem number_kind_ok (source : Slice U8) (range : text.TextRange) :
    action.number_kind source range ⦃ k => k = .Int ∨ k = .Float ∨ k = .Complex ⦄ := by
  unfold action.number_kind
  step*

end seedbed_python.parser
