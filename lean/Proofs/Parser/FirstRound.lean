import Proofs.Parser.Memo
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

private theorem first_descend (s : Parser) (pos x : Usize) (hx : 0 < x.val) :
    ∃ y, descend s pos x = ok (.Ok y) := by
  have h : (x - 1#usize) ⦃ _ => True ⦄ := by step*
  unfold descend
  rw [ite_eq_right (by scalar_tac : x ≠ 0#usize)]
  cases he : x - 1#usize with
  | ret y => exact ⟨y, by simp⟩
  | vis i k => rw [he] at h; exact ((WP.spec_vis i k).mp h).elim
  | div => rw [he] at h; exact (WP.spec_div.mp h).elim

private theorem first_seed (src : Slice U8) (s : Parser) (pos y : Usize) (m : Memoized)
    (hm : memo_get s pos m = ok .NoMatch) :
    left_recursive src s pos y m = ok (.Ok none, s) := by
  simp [left_recursive, hm, memo_found, no_match]

theorem primary_first (src : Slice U8) (s : Parser) (pos x : Usize)
    (hx : 0 < x.val) (hm : memo_get s pos .Primary = ok .NoMatch) :
    memo_dispatch src s pos x .Primary = expression.parse_atom src s pos x := by
  obtain ⟨y, hy⟩ := first_descend s pos x hx
  simp [memo_dispatch, expression.primary_raw, expression.attribute, expression.call_with_generator,
    expression.call, expression.subscript, expression.parse_primary, hy,
    core.result.Result.Insts.CoreOpsTry.branch, first_seed src s pos y .Primary hm, no_match]

theorem t_primary_first (src : Slice U8) (s : Parser) (pos x : Usize)
    (hx : 0 < x.val) (hm : memo_get s pos .TPrimary = ok .NoMatch) :
    memo_dispatch src s pos x .TPrimary = target.t_primary_atom src s pos x := by
  obtain ⟨y, hy⟩ := first_descend s pos x hx
  simp [memo_dispatch, target.t_primary_raw, target.t_primary_attribute, target.t_primary_subscript,
    target.t_primary_generator, target.t_primary_call, target.parse_t_primary, hy,
    core.result.Result.Insts.CoreOpsTry.branch, first_seed src s pos y .TPrimary hm, no_match]

theorem first_round_eq (src : Slice U8) (s : Parser) (pos x : Usize) (m : Memoized)
    (hx : 0 < x.val) (hm : memo_get s pos m = ok .NoMatch) :
    first_round src s pos x m = memo_dispatch src s pos x m := by
  unfold first_round
  cases m <;> first
    | rfl
    | exact (primary_first src s pos x hx hm).symm
    | exact (t_primary_first src s pos x hx hm).symm

theorem next_round_spec (src : Slice U8) (s : Parser) (pos x : Usize) (m : Memoized) (e : Usize)
    (P : core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Parser → Prop)
    (h : memo_dispatch src s pos x m ⦃ r s' => P r s' ⦄)
    (hf : e = pos → 0 < x.val → first_round src s pos x m ⦃ r s' => P r s' ⦄) :
    (if e = pos then
      if x > 0#usize then do
        let (r, s') ← first_round src s pos x m
        ok (s', r)
      else do
        let (r, s') ← memo_dispatch src s pos x m
        ok (s', r)
    else do
      let (r, s') ← memo_dispatch src s pos x m
      ok (s', r)) ⦃ s' r => P r s' ⦄ := by
  split
  · rename_i he
    split
    · step with hf he (by scalar_tac) as ⟨r, s', hr⟩
      exact hr
    · step with h as ⟨r, s', hr⟩
      exact hr
  · step with h as ⟨r, s', hr⟩
    exact hr

end seedbed_python.parser
