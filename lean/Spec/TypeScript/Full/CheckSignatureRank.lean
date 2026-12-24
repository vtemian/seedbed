import Spec.TypeScript.Full.CheckSegments
import Spec.TypeScript.Full.CheckChoiceParameterCheck
import Spec.TypeScript.Full.CheckChoiceReceiverCheck
import Spec.TypeScript.Full.CheckChoiceAccessorCheck
import Spec.TypeScript.Full.CheckJoinedRank

namespace Spec.TypeScript.Full.SignatureCheck

def active : CheckMask
  | .parameter_check, _ | .receiver_check, _ | .accessor_check, _ => true
  | r, label => JoinedCheck.active r label

def signatures : CheckSegment :=
  ((CheckSegment.ofGroup ChoiceParameterCheck.group ChoiceParameterCheck.registered
    ChoiceParameterCheck.independent).append
    (.ofGroup ChoiceReceiverCheck.group ChoiceReceiverCheck.registered
      ChoiceReceiverCheck.independent)).append
    (.ofGroup ChoiceAccessorCheck.group ChoiceAccessorCheck.registered
      ChoiceAccessorCheck.independent)

def part (active : CheckMask) (xs : RankedChecks)
    (order : rankedChecks active = xs ++ rankedChecks DialectCheck.active)
    (independent : IgnoresRegex (rankedChecks active)) : CheckSegment where
  entries := xs
  closed := by
    have recover := ranked_at active rfl
    rw [order, List.map_append, List.filterMap_append, ← ranked_at DialectCheck.active rfl] at recover
    exact List.append_cancel_right recover.symm
  stable := by
    intro p mem
    apply independent p
    rw [order]
    exact List.mem_append.mpr (.inl mem)

def all : CheckSegment :=
  (((part _ _ OperatorCheck.ranked OperatorCheck.independent).append signatures).append
    (part _ _ TupleCheck.ranked TupleCheck.independent)).append
    (.ofMask IndexCheck.active IndexCheck.independent)

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem ranked : rankedChecks active =
    ((OperatorCheck.entries ++ signatures.entries) ++ TupleCheck.group) ++
      rankedChecks IndexCheck.active := by
  rw [ordered]
  simp only [all, CheckSegment.append, part, CheckSegment.ofMask]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.SignatureCheck
