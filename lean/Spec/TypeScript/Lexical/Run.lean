import Spec.TypeScript.Lexical.Line

namespace Spec.TypeScript

abbrev Continue := Nat → Source → Bool

def runAux (keep : Continue) (pos : Nat) : Source → Nat
  | [] => pos
  | b :: bs => if keep b bs then runAux keep (pos + 1) bs else pos

def runEnd (keep : Continue) (src : Source) (pos : Nat) : Nat :=
  runAux keep pos (src.drop pos)

theorem runAux_bounds (keep : Continue) (pos : Nat) (bs : Source) :
    pos ≤ runAux keep pos bs ∧ runAux keep pos bs ≤ pos + bs.length := by
  induction bs generalizing pos with
  | nil => simp [runAux]
  | cons b bs ih =>
    rw [runAux]
    split
    · obtain ⟨hl, hh⟩ := ih (pos + 1)
      exact ⟨Nat.le_trans (Nat.le_succ _) hl, by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hh⟩
    · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩

theorem runEnd_bounds {keep : Continue} {src : Source} {pos : Nat} (h : pos ≤ src.length) :
    pos ≤ runEnd keep src pos ∧ runEnd keep src pos ≤ src.length := by
  simpa [runEnd, Nat.add_sub_of_le h] using runAux_bounds keep pos (src.drop pos)

theorem byte_suffix {src : Source} {pos : Nat} {s : ByteStep}
    (h : readByte src pos = some s) : src.drop pos = s.value :: src.drop s.next := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.drop_eq_getElem_cons hl

theorem runEnd_step {src : Source} {pos : Nat} {s : ByteStep}
    (h : readByte src pos = some s) (keep : Continue) :
    runEnd keep src pos = if keep s.value (src.drop s.next)
      then runEnd keep src s.next else pos := by
  have hn : s.next = pos + 1 := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  unfold runEnd
  rw [byte_suffix h, runAux, hn]

theorem runEnd_eof {src : Source} {pos : Nat} (h : readByte src pos = none) (keep : Continue) :
    runEnd keep src pos = pos := by
  have he : src.length ≤ pos := by simpa [readByte] using h
  simp [runEnd, List.drop_eq_nil_of_le he, runAux]

theorem matchBytes_suffix (src : Source) (pos : Nat) (bs : List Nat) :
    (matchBytes src pos bs).isSome = bs.isPrefixOf (src.drop pos) := by
  induction bs generalizing pos with
  | nil => simp [matchBytes]
  | cons b bs ih =>
    cases h : readByte src pos with
    | none =>
      have he : src.length ≤ pos := by simpa [readByte] using h
      simp [matchBytes, h, List.drop_eq_nil_of_le he]
    | some s =>
      by_cases he : s.value = b
      · simp [matchBytes, h, he, byte_suffix h, ih]
      · simp [matchBytes, h, he, byte_suffix h, List.isPrefixOf_cons_cons, Ne.symm he]

theorem matchBytes_drop_none (src : Source) (pos : Nat) (bs : List Nat) :
    matchBytes (src.drop pos) 0 bs = none ↔ matchBytes src pos bs = none := by
  simp only [← Option.not_isSome_iff_eq_none, matchBytes_suffix, List.drop_zero]

theorem line_drop_none (src : Source) (pos : Nat) :
    lineTerminatorSequence (src.drop pos) 0 = none ↔ lineTerminatorSequence src pos = none := by
  simp only [lineTerminatorSequence_none, matchBytes_drop_none]

example : runEnd (fun b _ => b == 32) [97, 32, 32, 98] 1 = 3 := by decide
example : runEnd (fun _ _ => true) [10] 2 = 2 := by decide

end Spec.TypeScript
