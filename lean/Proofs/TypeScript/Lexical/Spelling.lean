import Proofs.TypeScript.Lexical.NameRun
import Spec.TypeScript.Lexical.Replay

namespace Spec.TypeScript

private theorem Spells.prependUnit {src : Source} {pos stop : Nat} {accept : Nat → Bool}
    {u : IdentifierUnit} {us : List IdentifierUnit} (ht : Spells src u.next stop us)
    (h : identifierUnit accept src pos = .ok (some u)) : Spells src pos stop (u :: us) := by
  have hp := (identifierUnit_progress h).1
  exact .cons (replayUnit_some.mpr ⟨Nat.lt_of_lt_of_le hp ht.le, ht.le,
    (identifierUnit_some.mp h).2⟩) hp ht

private theorem Spells.prependAscii {src : Source} {pos next stop b : Nat} {us : List IdentifierUnit}
    (ht : Spells src next stop us) (h : matchBytes src pos [b] = some next)
    (hb : b < 128) (hn : b ≠ 92) : Spells src pos stop (⟨b, next, none⟩ :: us) := by
  have hw : next = pos + 1 := (matchBytes_bounds h).1
  have hp : pos < next := hw.symm ▸ Nat.lt_succ_self _
  refine .cons (replayUnit_some.mpr ⟨Nat.lt_of_lt_of_le hp ht.le, ht.le, hn, ?_⟩) hp ht
  have he : Lexical.utf8 b = [b] := by simp [Lexical.utf8, hb]
  apply sourceCharacter_scalar.mpr
  rw [he]
  refine ⟨by simp [Lexical.scalar_value]; scalar_tac, ?_, hw⟩
  obtain ⟨step, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  split at h
  next hv =>
    change src[pos] = b at hv
    rw [List.drop_eq_getElem_cons hi, hv]
    exact ⟨_, rfl⟩
  · contradiction

theorem NameSuffix.spells {src : Source} {jsx : Bool} {pos stop : Nat} {us : List IdentifierUnit}
    (h : NameSuffix src jsx pos us stop) : Spells src pos stop us := by
  induction h with
  | stop => exact .nil
  | more hs _ ih =>
    unfold identifierContinuation at hs
    split at hs
    next nextPos hm =>
      cases hs
      split at hm
      · exact ih.prependAscii hm (by decide) (by decide)
      · contradiction
    · exact ih.prependUnit hs

theorem readName_spells {src : Source} {pos : Nat} {jsx : Bool} {result : IdentifierName}
    (h : readName src pos jsx = .ok (some result)) :
    Spells src result.span.start result.span.stop result.units := by
  obtain ⟨first, us, stop, hs, ht, rfl⟩ := readName_iff.mp h
  exact ht.spells.prependUnit hs

theorem privateIdentifier_spells {src : Source} {pos : Nat} {result : IdentifierName}
    (h : privateIdentifier src pos = .ok (some result)) :
    Spells src result.span.start result.span.stop result.units := by
  unfold privateIdentifier at h
  split at h
  · cases h
  next start hs =>
    split at h
    · cases h
    · cases h
    next n hn =>
      cases h
      have ht := readName_spells hn
      rw [(readName_valid hn).1] at ht
      exact ht.prependAscii hs (by decide) (by decide)

end Spec.TypeScript
