import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.UnaryOmission

namespace Spec.TypeScript.Full

open Initial

private def buildsNode (f : Node → Node) : Prop := ∀ n, NonElision (f n)

private theorem infix_nonElision {r} (operand : Body r Node) (op : Infix r) :
    Produces (op.tail operand) buildsNode := by
  refine Produces.tag (Produces.build ?_)
  rintro _ ⟨_, _⟩ _ bad
  cases bad

private theorem tails_nonElision {r} {operand : Body r Node} {first : Infix r}
    {rest : List (Infix r)} : Produces (binaryTails operand first rest) buildsNode := by
  have add (xs : List (Infix r)) (acc : Body r (Node → Node)) (ok : Produces acc buildsNode) :
      Produces (xs.foldl (fun a op => .choice a (op.tail operand)) acc) buildsNode := by
    induction xs generalizing acc with
    | nil => exact ok
    | cons op xs ih => exact ih _ (Produces.choice ok (infix_nonElision operand op))
  exact add rest _ (infix_nonElision operand first)

private theorem assertion_nonElision (assertion : Assertion) : Produces assertion.tail buildsNode := by
  refine Produces.tag (Produces.build ?_)
  rintro _ ⟨_, _⟩ _ bad
  cases assertion <;> cases bad

private theorem assertionSuffix_nonElision : Produces assertionSuffix buildsNode := by
  have entry := Produces.choice (assertion_nonElision .asType) (assertion_nonElision .satisfies)
  have later : Produces afterType buildsNode :=
    Produces.choice tails_nonElision (Produces.choice tails_nonElision tails_nonElision)
  intro src d ctx pos stop tr value hit left
  obtain ⟨⟨build, ops⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, first, rest, _⟩ := Doc.eval_seq_hit.mp pair
  exact Produces.fold (Q := NonElision) (fun n (f : Node → Node) => f n)
    later rest (build left) (entry first left)

private theorem level_nonElision {r} {label : Alternative r} {operand : Body r Node}
    {first : Infix r} {rest : List (Infix r)} (child : Produces operand NonElision) :
    Produces (binaryLevel label operand first rest) NonElision :=
  Produces.foldLeft (Produces.tag child) tails_nonElision

private theorem multiplicative_nonElision : Produces multiplicative NonElision :=
  level_nonElision (Produces.ofRule exponentiationExpression (by intros; rfl) power_nonElision)

private theorem additive_nonElision : Produces additive NonElision :=
  level_nonElision (Produces.ofRule multiplicative (by intros; rfl) multiplicative_nonElision)

private theorem shift_nonElision : Produces shift NonElision :=
  level_nonElision (Produces.ofRule additive (by intros; rfl) additive_nonElision)

theorem relational_nonElision : Produces relational NonElision :=
  Produces.foldLeft (Produces.tag (Produces.ofRule shift (by intros; rfl) shift_nonElision))
    (Produces.choice tails_nonElision assertionSuffix_nonElision)

private theorem equality_nonElision : Produces equality NonElision :=
  level_nonElision (Produces.ofRule relational (by intros; rfl) relational_nonElision)

private theorem bitwiseAnd_nonElision : Produces bitwiseAnd NonElision :=
  level_nonElision (Produces.ofRule equality (by intros; rfl) equality_nonElision)

private theorem bitwiseXor_nonElision : Produces bitwiseXor NonElision :=
  level_nonElision (Produces.ofRule bitwiseAnd (by intros; rfl) bitwiseAnd_nonElision)

private theorem bitwiseOr_nonElision : Produces bitwiseOr NonElision :=
  level_nonElision (Produces.ofRule bitwiseXor (by intros; rfl) bitwiseXor_nonElision)

private theorem logicalAnd_nonElision : Produces logicalAnd NonElision :=
  level_nonElision (Produces.ofRule bitwiseOr (by intros; rfl) bitwiseOr_nonElision)

theorem logicalOr_nonElision : Produces logicalOr NonElision :=
  level_nonElision (Produces.ofRule logicalAnd (by intros; rfl) logicalAnd_nonElision)

end Spec.TypeScript.Full
