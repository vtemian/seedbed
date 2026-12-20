import Proofs.TypeScript.Lexical.UnitProgress
import Spec.TypeScript.Lexical.IdentifierName

namespace Spec.TypeScript

theorem identifierContinuation_progress {src : Source} {pos : Nat} {jsx : Bool} {u : IdentifierUnit}
    (h : identifierContinuation src pos jsx = .ok (some u)) : pos < u.next ∧ u.next ≤ src.length := by
  unfold identifierContinuation at h
  split at h
  next stop hs =>
    cases h
    split at hs
    · obtain ⟨hw, hb⟩ := matchBytes_bounds hs
      exact ⟨by rw [hw]; exact Nat.lt_succ_self _, hb (by decide)⟩
    · contradiction
  · exact identifierUnit_progress h

inductive NameSuffix (src : Source) (jsx : Bool) : Nat → List IdentifierUnit → Nat → Prop
  | stop {pos} : identifierContinuation src pos jsx = .ok none → NameSuffix src jsx pos [] pos
  | more {pos u us stop} : identifierContinuation src pos jsx = .ok (some u) →
      NameSuffix src jsx u.next us stop → NameSuffix src jsx pos (u :: us) stop

theorem NameSuffix.run {src : Source} {jsx : Bool} {next stop : Nat} {us : List IdentifierUnit}
    (h : NameSuffix src jsx next us stop) {pos : Nat} {first : IdentifierUnit}
    (hb : pos < first.next ∧ first.next ≤ src.length) (he : first.next = next) :
    nameRun src jsx pos first = .ok ⟨⟨pos, stop⟩, first :: us⟩ := by
  induction h generalizing first pos with
  | stop hs => rw [nameRun, dite_eq_left hb, he, hs]
  | more hs _ ih =>
    rw [nameRun, dite_eq_left hb, he, hs]
    simp only [ih (identifierContinuation_progress hs) rfl]
    rfl

theorem nameRun_suffix {src : Source} {jsx : Bool} {pos : Nat} {first : IdentifierUnit}
    {result : IdentifierName} (h : nameRun src jsx pos first = .ok result) :
    ∃ us stop, result = ⟨⟨pos, stop⟩, first :: us⟩ ∧ NameSuffix src jsx first.next us stop := by
  rw [nameRun] at h
  split at h
  · split at h
    · cases h
    next hs =>
      cases h
      exact ⟨[], _, rfl, .stop hs⟩
    next u hs =>
      split at h
      · cases h
      next rest hr =>
        cases h
        obtain ⟨us, stop, rfl, ht⟩ := nameRun_suffix hr
        exact ⟨u :: us, stop, rfl, .more hs ht⟩
  · cases h
termination_by src.length - pos
decreasing_by
  have hb : pos < first.next ∧ first.next ≤ src.length := by assumption
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hb.1 hb.2) hb.1

theorem readName_iff {src : Source} {pos : Nat} {jsx : Bool} {result : IdentifierName} :
    readName src pos jsx = .ok (some result) ↔
      ∃ first us stop, identifierStart src pos = .ok (some first) ∧
        NameSuffix src jsx first.next us stop ∧ result = ⟨⟨pos, stop⟩, first :: us⟩ := by
  constructor
  · intro h
    unfold readName at h
    split at h
    · cases h
    · cases h
    next first hs =>
      split at h
      · cases h
      next _ hr =>
        cases h
        obtain ⟨us, stop, hn, ht⟩ := nameRun_suffix hr
        exact ⟨first, us, stop, hs, ht, hn⟩
  · rintro ⟨first, us, stop, hs, ht, rfl⟩
    simp [readName, hs, ht.run (identifierUnit_progress hs) rfl]

end Spec.TypeScript
