import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JsxElementEval
import Spec.TypeScript.Full.JsxOpeningEval
import Spec.TypeScript.Full.PrimaryOmission
import Spec.TypeScript.Full.TypeAssertionEval

namespace Spec.TypeScript.Full

open Initial

private theorem jsxElement_nonElision : Produces jsxElement NonElision := by
  intro src d ctx pos stop tr value hit
  obtain ⟨opening, _, _, tail, _, first, _, valid, rfl, _⟩ := jsxElement_hit hit
  rcases valid with rfl | ⟨_, _, rfl, _⟩
  · cases d with
    | zero => cases first
    | succ d =>
      change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxOpeningElement = _ at first
      obtain ⟨_, _, _, _, _, _, self, _, _, _, _, _, _, kind, _⟩ := jsxOpeningElement_hit first
      change opening.kind ≠ .omittedExpression
      rw [kind]
      cases self <;> decide
  · intro bad
    cases bad

private theorem jsxRoot_nonElision {r : Rule} : Produces (jsxRoot (r := r)) NonElision := by
  refine Produces.within (Produces.choice (Produces.ofRule jsxFragment (by intros; rfl) ?_)
    (Produces.ofRule jsxElement (by intros; rfl) jsxElement_nonElision))
  refine Produces.tag (Produces.build ?_)
  rintro _ ⟨_, _, _, _⟩ bad
  cases bad

private theorem updateTail_nonElision :
    Produces updateTail (fun build => ∀ n, NonElision (build n)) := by
  refine Produces.choice ?_ ?_
  all_goals
    refine Produces.tag (Produces.build ?_)
    intro _ _ _ bad
    cases bad

private theorem updateOperand_nonElision : Produces updateOperand NonElision := by
  intro src d ctx pos stop tr value hit
  obtain ⟨⟨head, tail⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hh, ht, _⟩ := Doc.eval_seq_hit.mp pair
  cases tail with
  | none =>
    obtain ⟨_, _, first, _⟩ := Doc.eval_tag_hit.mp hh
    exact Produces.ofRule leftHandSide (by intros; rfl) leftHandSide_nonElision first
  | some build => exact updateTail_nonElision (Doc.eval_opt_some.mp ht) head

private theorem jsxUpdate_nonElision : Produces jsxUpdate NonElision := by
  intro src d ctx pos stop tr value hit
  obtain ⟨_, _, inner, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, root, _⟩, valid, rfl⟩ := Doc.eval_map_hit.mp inner
  obtain ⟨_, _, _, _, rest, _⟩ := Doc.eval_seq_hit.mp (Doc.eval_validate_hit.mp valid).1
  obtain ⟨_, _, _, parsed, _, _⟩ := Doc.eval_seq_hit.mp rest
  exact jsxRoot_nonElision (Doc.eval_cut_hit.mp parsed)

theorem update_nonElision : Produces updateExpression NonElision := by
  refine Produces.choice ?_ (Produces.choice ?_
    (Produces.choice jsxUpdate_nonElision updateOperand_nonElision))
  all_goals
    refine Produces.tag (Produces.build ?_)
    rintro _ ⟨_, _⟩ bad
    cases bad

theorem unary_nonElision : Produces unaryExpression NonElision := by
  refine Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_
    (Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ ?rest))))))
  case rest =>
    refine Produces.choice (Produces.tag (Produces.ofRule awaitExpression (by intros; rfl) ?_))
      (Produces.choice (Produces.tag ?_)
        (Produces.choice (Produces.tag (Produces.snd (Produces.cut jsxRoot_nonElision)))
          (Produces.tag (Produces.within
            (Produces.ofRule updateExpression (by intros; rfl) update_nonElision)))))
    · refine Produces.tag (Produces.build ?_)
      rintro _ ⟨_, _⟩ bad
      cases bad
    · intro src d ctx pos stop tr value hit
      rw [Doc.eval_ref] at hit
      cases d with
      | zero => cases hit
      | succ d =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := typeAssertion_hit hit
        intro bad
        cases bad
  all_goals
    refine Produces.tag (Produces.build ?_)
    rintro _ ⟨_, _⟩ bad
    cases bad

theorem power_nonElision : Produces exponentiationExpression NonElision := by
  intro src d ctx pos stop tr value hit
  obtain ⟨⟨base, tail⟩, pair, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  cases tail with
  | some action =>
    obtain ⟨_, _⟩ := action
    intro bad
    cases bad
  | none =>
    obtain ⟨_, _, _, hh, _, _⟩ := Doc.eval_seq_hit.mp pair
    obtain ⟨_, _, inner, _⟩ := Doc.eval_tag_hit.mp hh
    obtain ⟨⟨_, _, _⟩, valid, rfl⟩ := Doc.eval_map_hit.mp inner
    obtain ⟨_, _, _, _, rest, _⟩ := Doc.eval_seq_hit.mp (Doc.eval_validate_hit.mp valid).1
    obtain ⟨_, _, _, parsed, _, _⟩ := Doc.eval_seq_hit.mp rest
    exact Produces.ofRule unaryExpression (by intros; rfl) unary_nonElision parsed

end Spec.TypeScript.Full
