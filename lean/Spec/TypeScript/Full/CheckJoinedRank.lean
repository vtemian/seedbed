import Spec.TypeScript.Full.CheckOperatorRank
import Spec.TypeScript.Full.CheckTupleRank
import Spec.TypeScript.Full.CheckIndexRank

namespace Spec.TypeScript.Full.JoinedCheck

def active : CheckMask
  | .operator_check, _ | .tuple_check, _ => true
  | r, label => IndexCheck.active r label

private theorem prefix_indices {mask : CheckMask} {xs : RankedChecks}
    (ordered : rankedChecks mask = xs ++ rankedChecks DialectCheck.active) :
    (xs.map Prod.snd).filterMap indexedCheck = xs := by
  have recover := ranked_at mask rfl
  rw [ordered, List.map_append, List.filterMap_append, ← ranked_at DialectCheck.active rfl] at recover
  exact List.append_cancel_right recover.symm

theorem ranked : rankedChecks active =
    (OperatorCheck.entries ++ TupleCheck.group ++ IndexCheck.ranks) ++
      rankedChecks DialectCheck.active := by
  have positions : (rankedChecks active).map Prod.snd =
      (OperatorCheck.entries ++ TupleCheck.group ++ rankedChecks IndexCheck.active).map Prod.snd :=
    by decide +kernel
  rw [ranked_at active positions, List.map_append, List.map_append,
    List.filterMap_append, List.filterMap_append, prefix_indices OperatorCheck.ranked,
    prefix_indices TupleCheck.ranked, ← ranked_at IndexCheck.active rfl,
    IndexCheck.ranked, List.append_assoc (OperatorCheck.entries ++ TupleCheck.group)]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ranked, List.append_assoc (OperatorCheck.entries ++ TupleCheck.group), ← IndexCheck.ranked]
  intro p mem
  rcases List.mem_append.mp mem with early | tail
  · rcases List.mem_append.mp early with op | tuple
    · apply OperatorCheck.independent p
      rw [OperatorCheck.ranked]
      exact List.mem_append.mpr (.inl op)
    · apply TupleCheck.independent p
      rw [TupleCheck.ranked]
      exact List.mem_append.mpr (.inl tuple)
  · exact IndexCheck.independent p tail

end Spec.TypeScript.Full.JoinedCheck
