import Spec.TypeScript.Full.CheckEnum
import Spec.TypeScript.Full.CheckAttributes

namespace Spec.TypeScript.Full

def indexedCheck (k : Nat) : Option (SyntaxCheck × Nat) :=
  syntaxChecks[k]?.map fun c => (c, k)

private theorem ranked_indices (xs : RankedChecks) (member : ∀ p ∈ xs, p ∈ syntaxChecks.zipIdx) :
    (xs.map Prod.snd).filterMap indexedCheck = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨entry, k⟩ := p
    have head := List.mk_mem_zipIdx_iff_getElem?.mp (member (entry, k) (.head _))
    have tail := ih fun p mem => member p (.tail _ mem)
    rw [List.map_cons, List.filterMap_cons, tail]
    simp only [indexedCheck, head, Option.map_some]

theorem ranked_at (active : CheckMask) {positions : List Nat}
    (exactPositions : (rankedChecks active).map Prod.snd = positions) :
    rankedChecks active = positions.filterMap indexedCheck := by
  rw [← exactPositions]
  exact (ranked_indices _ fun _ mem => (List.mem_filter.mp mem).1).symm

namespace DialectCheck

def duplicate := dialectChecks[0]'(by decide)
def empty := dialectChecks[1]'(by decide)
def comma := dialectChecks[2]'(by decide)
def assertion := dialectChecks[3]'(by decide)
def arrow := dialectChecks[4]'(by decide)

theorem suffix : syntaxChecks.drop 329 =
    dialectChecks ++ dynamicNameChecks ++ formChecks := by
  have tail : dialectChecks ++ dynamicNameChecks ++ formChecks <:+ syntaxChecks := by
    unfold syntaxChecks
    apply List.suffix_append_self_iff.mpr
    apply List.suffix_append_self_iff.mpr
    exact List.suffix_append _ _
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  exact tail.symm

theorem duplicate_index : syntaxChecks[329]? = some duplicate := by
  rw [← List.head?_drop, suffix]
  rfl

theorem empty_index : syntaxChecks[330]? = some empty := by
  rw [← List.head?_drop, show 330 = 329 + 1 from rfl, ← List.drop_drop, suffix]
  rfl

theorem comma_index : syntaxChecks[331]? = some comma := by
  rw [← List.head?_drop, show 331 = 329 + 2 from rfl, ← List.drop_drop, suffix]
  rfl

theorem assertion_index : syntaxChecks[332]? = some assertion := by
  rw [← List.head?_drop, show 332 = 329 + 3 from rfl, ← List.drop_drop, suffix]
  rfl

theorem arrow_index : syntaxChecks[333]? = some arrow := by
  rw [← List.head?_drop, show 333 = 329 + 4 from rfl, ← List.drop_drop, suffix]
  rfl

def active : CheckMask
  | .duplicate_jsx_attribute, name => name == "repeated_name"
  | .jsx_check, _ => true
  | .angle_check, _ => true
  | r, name => EnumCheck.active r name

theorem ranked : rankedChecks active =
    [(EnumCheck.entry, 328), (duplicate, 329), (empty, 330), (comma, 331),
      (assertion, 332), (arrow, 333)] := by
  rw [ranked_at active (positions := [328, 329, 330, 331, 332, 333]) (by decide +kernel)]
  simp only [List.filterMap_cons, indexedCheck, EnumCheck.index, duplicate_index, empty_index, comma_index,
    assertion_index, arrow_index, Option.map_some, List.filterMap_nil]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ranked]
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

end DialectCheck

end Spec.TypeScript.Full
