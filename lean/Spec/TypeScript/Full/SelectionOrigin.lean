import Spec.TypeScript.Full.SourceFile

namespace Spec.TypeScript.Full

open Initial (AwaitCursor)

variable {src : Source} {kind : FileKind} {first : List (FirstElement src kind)}
  {again : Bool} {cursor : FileCursor src kind}

private def remaining : FileCursor src kind → List (FirstElement src kind)
  | .done => []
  | .retain x rest => x :: rest
  | .reparse targets => targets

private theorem remaining_targets {x : FirstElement src kind} {rest : List (FirstElement src kind)}
    (h : x :: rest ⊆ first) : rest.dropWhile (fun e => e.mark.candidate) ⊆ first :=
  List.Subset.trans (List.dropWhile_subset _) (List.subset_of_cons_subset h)

private theorem remaining_begin (again : Bool) {xs : List (FirstElement src kind)} (h : xs ⊆ first) :
    remaining (AwaitCursor.beginFile FirstElement.mark kind again xs) ⊆ first := by
  cases xs with
  | nil => exact h
  | cons x rest =>
    rw [AwaitCursor.beginFile]
    split
    · exact remaining_targets h
    · exact h

private theorem firstCursor_members (xs : List (FirstElement src kind)) :
    remaining (firstCursor xs) ⊆ xs :=
  remaining_begin (needsReparse xs) (List.Subset.refl xs)

private theorem remaining_next (again : Bool) (stop : Nat) (h : remaining cursor ⊆ first) :
    remaining (nextCursor again cursor stop) ⊆ first := by
  cases cursor with
  | done => exact h
  | retain x rest =>
    change x :: rest ⊆ first at h
    exact remaining_begin again (List.subset_of_cons_subset h)
  | reparse targets =>
    cases targets with
    | nil => exact h
    | cons x rest =>
      change x :: rest ⊆ first at h
      rw [nextCursor, AwaitCursor.advance]
      split
      · exact h
      · split
        · exact remaining_targets h
        · exact h

private theorem picks_origin {pos stop : Nat} {items : List (FileElement src kind)} {eof : Token}
    (valid : Picks again pos cursor items stop eof) :
    remaining cursor ⊆ first → ∀ e ∈ items,
      (e.pass = .first ∧ ∃ x ∈ first, x.item = e ∧ x.diagnostic = none) ∨
      (e.pass = .reparse ∧ again = true ∧ kind.ambient = false) := by
  induction valid with
  | finish => intro _ _ member; cases member
  | @cons _ _ head _ _ _ pick _ _ ih =>
    intro subset e member
    rcases List.mem_cons.mp member with eq | tail
    · subst e
      cases pick with
      | @keep x rest clean =>
        change x :: rest ⊆ first at subset
        exact .inl ⟨x.original clean, x, subset List.mem_cons_self, rfl, clean⟩
      | replace active regular pass => exact .inr ⟨pass, active, regular⟩
    · exact ih (remaining_next again head.stop subset) e tail

theorem SourceFile.origin (f : SourceFile src kind) {e : FileElement src kind}
    (member : e ∈ f.selected.items) :
    (e.pass = .first ∧ ∃ x ∈ f.first, x.item = e ∧ x.diagnostic = none) ∨
    (e.pass = .reparse ∧ needsReparse f.first = true ∧ kind.ambient = false) :=
  picks_origin f.selected.valid (firstCursor_members f.first) e member

end Spec.TypeScript.Full
