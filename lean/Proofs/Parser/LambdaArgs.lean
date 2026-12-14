import Proofs.Parser.LambdaActions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

syntax "auto_args" : tactic
macro_rules
  | `(tactic| auto_args) => `(tactic| (step*; all_goals first
    | assumption
    | (simp_all [alloc.vec.Vec.deref, starOptSz, starSz]; scalar_tac)
    | (refine ⟨by assumption, by grow_chain, ?_⟩; intro id h; simp_all)
    | (split <;> auto_args)))

@[step]
theorem make_arguments_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : action.ArgumentParts) (start e : Usize) (hg : Good toks s) (hr : Room toks)
    (hs : partsSz parts + start.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    action.make_arguments s parts start e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ id, r = .Ok id → id.val < s'.arena.nodes.val.length ⦄ := by
  unfold action.make_arguments
  have hR := hr
  unfold partsSz at hs
  unfold Room at hr
  auto_args


@[step]
theorem empty_arguments_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    action.empty_arguments s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ id, r = .Ok id → id.val < s'.arena.nodes.val.length ⦄ := by
  unfold action.empty_arguments
  step*

@[step]
theorem finish_parameters_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : action.ArgumentParts) (start e : Usize) (hg : Good toks s) (hr : Room toks)
    (hs : partsSz parts + start.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    lambda.finish_parameters s parts start e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks start s' r ⦄ := by
  unfold lambda.finish_parameters
  step*
  all_goals first
    | (refine ⟨by assumption, by grow_chain, ?_⟩; simp_all [HitOk, unbranch]; scalar_tac)
    | (refine ⟨by assumption, by grow_chain, ?_⟩; simp_all [HitOk, unbranch])

end seedbed_python.parser
