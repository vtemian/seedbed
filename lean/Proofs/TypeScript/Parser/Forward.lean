import Proofs.TypeScript.Parser.ExpressionStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.expression

open Spec.TypeScript Spec.TypeScript.Initial

private theorem tagged {src : Source} {s : Parser} {depth : Usize}
    {f : Usize → Computation Parsed} {answer : Reply Node}
    (h : s.log.Valid) (owner : Rule) (label : String) (pos : Usize)
    {child : Usize → Reply Node}
    (ih : ∀ d : Usize, depth.val = d.val + 1 →
      f d ⦃ r out => NodePost src s r out (child d) ⦄)
    (hz : depth = 0#usize → answer = .fail .exhausted)
    (hs : ∀ d : Usize, depth.val = d.val + 1 → answer = markReply owner label pos.val (child d)) :
    (if depth = 0#usize then ok (.Err .Exhausted, s)
     else do let i ← depth - 1#usize; f i) ⦃ r out => NodePost src s r out answer ⦄ := by
  split
  next he => simp [hz he, NodePost, Post, h]
  next =>
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [hs d he]
    apply WP.spec_mono (ih d he)
    rintro ⟨_, _⟩ hp
    apply Post.mark
    exact hp

theorem expression_step (src : Slice U8) (depth : Usize)
    (ih : SmallerExpressions src depth) : ExpressionSpec src depth := by
  intro s pos h
  unfold parse_expression
  apply tagged h .expression "assignment" pos
    (fun d hd => (ih d hd).assignment s pos h)
  · rintro rfl; rfl
  · intro d he; rw [he]; rfl

theorem concise_step (src : Slice U8) (depth : Usize)
    (ih : SmallerExpressions src depth) : ConciseSpec src depth := by
  intro s pos h
  unfold parse_concise_body
  apply tagged h .concise_body "expression" pos
    (fun d hd => (ih d hd).assignment s pos h)
  · rintro rfl; rfl
  · intro d he; rw [he]; rfl

theorem conditional_step (src : Slice U8) (depth : Usize)
    (ih : SmallerExpressions src depth) : ConditionalSpec src depth := by
  intro s pos h
  unfold parse_conditional_expression
  apply tagged h .conditional_expression "binary" pos
    (fun d hd => (ih d hd).shift s pos h)
  · rintro rfl; rfl
  · intro d he; rw [he]; rfl

end seedbed_typescript.parser.expression
