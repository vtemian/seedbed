import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full

structure CheckSegment where
  entries : RankedChecks
  closed : (entries.map Prod.snd).filterMap indexedCheck = entries
  stable : IgnoresRegex entries

namespace CheckSegment

def ofGroup {r : Rule} (g : ChoiceGroup r) (registered : g.Registered)
    (stable : IgnoresRegex g.entries) : CheckSegment where
  entries := g.entries
  closed := by
    change ((g.rows.map g.row).map Prod.snd).filterMap indexedCheck = g.entries
    rw [List.map_map]
    exact registered
  stable := stable

def ofMask (active : CheckMask) (stable : IgnoresRegex (rankedChecks active)) : CheckSegment where
  entries := rankedChecks active
  closed := (ranked_at active rfl).symm
  stable := stable

def append (left right : CheckSegment) : CheckSegment where
  entries := left.entries ++ right.entries
  closed := by rw [List.map_append, List.filterMap_append, left.closed, right.closed]
  stable := by
    intro p mem
    rcases List.mem_append.mp mem with l | r
    · exact left.stable p l
    · exact right.stable p r

theorem ranked (s : CheckSegment) (active : CheckMask)
    (positions : (rankedChecks active).map Prod.snd = s.entries.map Prod.snd) :
    rankedChecks active = s.entries :=
  (ranked_at active positions).trans s.closed

end CheckSegment

end Spec.TypeScript.Full
