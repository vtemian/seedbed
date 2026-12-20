import Proofs.TypeScript.Parser.ExpressionStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.expression

open Spec.TypeScript Spec.TypeScript.Initial

private theorem run_assignment (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .assignment_expression ctx pos =
      choiceReply
        (markReply .assignment_expression "arrow" pos (run grammar src depth .arrow_function ctx pos))
        (markReply .assignment_expression "conditional" pos
          (run grammar src depth .conditional_expression ctx pos)) := rfl

theorem assignment_step (src : Slice U8) (depth : Usize)
    (ih : SmallerExpressions src depth) : AssignmentSpec src depth := by
  intro s pos h
  unfold parse_assignment_expression
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next hz =>
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    have smaller := ih d he
    rw [he, run_assignment]
    apply Post.choice
    · apply WP.spec_mono (smaller.arrow s pos h)
      rintro ⟨_, _⟩ ha
      apply Post.mark
      exact ha
    · intro r t hn
      cases r with
      | Ok => rfl
      | Err e => cases e <;> first | contradiction | rfl
    intro t hm ht _
    rw [← hm]
    apply WP.spec_mono (smaller.conditional t pos ht)
    rintro ⟨_, _⟩ hc
    apply Post.mark
    exact hc

end seedbed_typescript.parser.expression
