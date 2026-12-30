import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.BinaryOmission

namespace Spec.TypeScript.Full

open Initial

theorem yieldExpression_kind : Produces yieldExpression (fun n => n.kind = .yieldExpression) := by
  refine Produces.choice (Produces.tag (Produces.build ?_))
    (Produces.choice (Produces.tag (Produces.build ?_)) (Produces.tag (Produces.build ?_)))
  · rintro _ ⟨⟨_, _⟩, _, _⟩
    rfl
  · rintro _ ⟨⟨_, _⟩, _, _⟩
    rfl
  · intros
    rfl

private theorem simpleArrow_nonElision (label : Alternative .arrow_function) (isAsync : Bool) :
    Produces (simpleArrow label isAsync) NonElision := by
  refine Produces.tag (Produces.build ?_)
  rintro _ ⟨_, _⟩ bad
  cases bad

private theorem delimitedArrow_nonElision (label : Alternative .arrow_function)
    (isAsync generic : Bool) : Produces (delimitedArrow label isAsync generic) NonElision := by
  refine Produces.tag (Produces.choice (Produces.build ?_) (Produces.snd (Produces.build ?_)))
  · rintro _ ⟨_, _, _⟩ bad
    cases bad
  · rintro _ ⟨⟨_, _⟩, _⟩ bad
    cases bad

theorem arrow_nonElision : Produces arrowFunction NonElision := by
  refine Produces.choice (simpleArrow_nonElision _ _) (Produces.choice (simpleArrow_nonElision _ _)
    (Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ ?_))))
  all_goals exact delimitedArrow_nonElision _ _ _

private theorem arrowForm_nonElision (lang : JavaScript.Language) :
    Produces (JavaScript.arrowForm lang) NonElision := by
  cases lang
  case typescript => exact arrow_nonElision
  refine Produces.choice (simpleArrow_nonElision _ _) (Produces.choice (simpleArrow_nonElision _ _)
    (Produces.choice (delimitedArrow_nonElision _ _ _)
      (Produces.choice ?_ (Produces.choice (delimitedArrow_nonElision _ _ _) ?_))))
  all_goals
    intro src d ctx pos stop tr value hit
    cases hit

theorem conditional_nonElision : Produces conditionalExpression NonElision := by
  intro src d ctx pos stop tr value hit
  obtain ⟨⟨test, tail⟩, pair, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  cases tail with
  | none =>
    obtain ⟨_, _, _, head, _, _⟩ := Doc.eval_seq_hit.mp pair
    obtain ⟨_, _, first, _⟩ := Doc.eval_tag_hit.mp head
    exact Produces.ofRule logicalOr (by intros; rfl) logicalOr_nonElision first
  | some rest =>
    obtain ⟨_, _, _, _⟩ := rest
    intro bad
    cases bad

theorem assignment_not_omitted {src : Read.Input} {d ctx pos stop tr} {node : Node}
    (hit : Read.run grammar src d .assignment_expression ctx pos = .hit node stop tr) :
    node.kind ≠ .omittedExpression := by
  cases d with
  | zero => cases hit
  | succ d =>
    rcases assignment_hit hit with ⟨_, hy, _⟩ | ⟨_, rest⟩
    · have kind := Produces.runHit yieldExpression (by intros; rfl) yieldExpression_kind hy
      change node.kind = .yieldExpression at kind
      rw [kind]
      decide
    rcases rest with ⟨_, ha, _⟩ | ⟨_, fallback⟩
    · cases d with
      | zero => cases ha
      | succ d =>
        rw [Read.run_step (JavaScript.grammar_arrow src.language) (by decide)] at ha
        exact arrowForm_nonElision src.language ha
    rcases assignmentFallback_hit fallback with ⟨_, hc, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact Produces.runHit conditionalExpression (by intros; rfl) conditional_nonElision hc
    · intro bad
      cases bad

end Spec.TypeScript.Full
