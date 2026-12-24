import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Produces
import Spec.TypeScript.ScopedSeq

namespace Spec.TypeScript.Full

open Initial

private theorem literal_nonElision : Produces literal NonElision := by
  refine Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_
    (Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ ?_)))))
  all_goals
    refine Produces.tag (Produces.build ?_)
    intro _ _ bad
    cases bad

private theorem super_nonElision {r : Rule} :
    Produces (r := r) (.ref .super_keyword) NonElision := by
  refine Produces.ofRule superKeyword (by intros; rfl) (Produces.tag (Produces.build ?_))
  intro _ _ bad
  cases bad

private theorem atom_nonElision : Produces primaryAtom NonElision := by
  refine Produces.choice (Produces.tag (Produces.ofRule literal (by intros; rfl) literal_nonElision))
    (Produces.choice (Produces.tag (Produces.ofRule thisExpression (by intros; rfl) ?_))
      (Produces.choice (Produces.tag super_nonElision)
        (Produces.choice (Produces.tag (Produces.ofRule privateName (by intros; rfl) ?_))
          (Produces.tag (Produces.ofRule identifierReference (by intros; rfl) ?_)))))
  all_goals
    refine Produces.tag (Produces.build ?_)
    intro _ _ bad
    cases bad

private theorem class_nonElision : Produces classExpression NonElision := by
  intro src d ctx pos stop tr value hit
  obtain ⟨_, _, inner, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨mods, n⟩, pair, rfl⟩ := Doc.eval_map_hit.mp inner
  obtain ⟨_, _, _, _, core, _⟩ := Doc.eval_scopedSeq_hit.mp pair
  simp only [classCore] at core
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp core
  cases mods <;> intro bad <;> cases bad

private theorem function_nonElision : Produces functionExpression NonElision := by
  refine Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ ?_))
  all_goals
    refine Produces.tag (Produces.build ?_)
    rintro _ ⟨⟨_, _⟩, _, _, _, _, _, _⟩ bad
    cases bad

private theorem meta_nonElision {r : Rule} (label : Alternative r) (keyword : TokenKind) :
    Produces (metaStart label keyword) NonElision := by
  refine Produces.tag (Produces.snd (Produces.ofRule metaProperty (by intros; rfl)
    (Produces.choice ?_ ?_)))
  all_goals
    refine Produces.tag (Produces.build ?_)
    rintro _ ⟨_, _, _⟩ bad
    cases bad

theorem primary_nonElision : Produces primaryExpression NonElision := by
  refine Produces.choice (Produces.tag (Produces.build ?_))
    (Produces.choice (Produces.tag (Produces.ofRule arrayLiteral (by intros; rfl) ?_))
      (Produces.choice (Produces.tag (Produces.ofRule objectLiteral (by intros; rfl) ?_))
        (Produces.choice (Produces.tag (Produces.ofRule templateExpression (by intros; rfl) ?_))
          (Produces.choice (meta_nonElision _ _)
            (Produces.choice (Produces.tag (Produces.ofRule newExpression (by intros; rfl) ?_))
              (Produces.choice ?_ (Produces.choice ?_ atom_nonElision)))))))
  · rintro _ ⟨_, _, _⟩ bad
    cases bad
  · refine Produces.tag (Produces.build ?_)
    intro _ _ bad
    cases bad
  · refine Produces.tag (Produces.build ?_)
    intro _ _ bad
    cases bad
  · refine Produces.choice (Produces.tag (Produces.build ?_)) (Produces.tag (Produces.build ?_))
    · intro _ _ bad
      cases bad
    · rintro _ ⟨_, _, _⟩ bad
      cases bad
  · refine Produces.build ?_
    rintro _ ⟨⟨_, _⟩, _, _⟩ bad
    cases bad
  · exact Produces.tag (Produces.snd
      (Produces.ofRule classExpression (by intros; rfl) class_nonElision))
  · exact Produces.tag (Produces.snd
      (Produces.ofRule functionExpression (by intros; rfl) function_nonElision))

private theorem leftHead_nonElision : Produces leftHead NonElision := by
  refine Produces.choice (Produces.tag (Produces.ofRule superExpression (by intros; rfl) ?_))
    (Produces.choice (Produces.tag (Produces.ofRule importHead (by intros; rfl) ?_))
      (Produces.choice (meta_nonElision _ _)
        (Produces.tag (Produces.ofRule primaryExpression (by intros; rfl) primary_nonElision))))
  · refine Produces.choice ?_ (Produces.choice ?_ ?_)
    all_goals exact Produces.tag (Produces.fst super_nonElision)
  · refine Produces.choice ?_ ?_
    all_goals
      refine Produces.tag (Produces.build ?_)
      rintro _ ⟨_, _⟩ bad
      cases bad

theorem Suffix.build_nonElision (flags : Flags) (q : Option Node) (head : Node) (s : Suffix) :
    NonElision (Suffix.build flags q head s) := by
  obtain ⟨action, _⟩ := s
  cases action <;> intro bad <;> cases bad

private theorem group_nonElision (ctx : Context) (head : Node) (part : AccessGroup) :
    NonElision (applyGroup ctx head part) := by
  cases part with
  | inl s => exact Suffix.build_nonElision _ _ _ _
  | inr chain =>
    let flags := { Flags.ofContext ctx with optionalChain := true }
    have keep (xs : List Suffix) (v : Node) (ok : NonElision v) :
        NonElision (xs.foldl (Suffix.build flags none) v) := by
      induction xs generalizing v with
      | nil => exact ok
      | cons s xs ih => exact ih _ (Suffix.build_nonElision _ _ _ _)
    exact keep chain.rest _ (Suffix.build_nonElision _ _ _ _)

theorem leftHandSide_nonElision : Produces leftHandSide NonElision := by
  intro src d ctx pos stop tr value hit
  obtain ⟨⟨head, parts⟩, pair, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨_, _, _, first, _, _⟩ := Doc.eval_seq_hit.mp pair
  have keep (xs : List AccessGroup) (v : Node) (ok : NonElision v) :
      NonElision (xs.foldl (applyGroup ctx) v) := by
    induction xs generalizing v with
    | nil => exact ok
    | cons s xs ih => exact ih _ (group_nonElision _ _ _)
  exact keep parts head (leftHead_nonElision first)

end Spec.TypeScript.Full
