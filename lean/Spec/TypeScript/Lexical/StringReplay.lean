import Spec.TypeScript.Lexical.StringLiteralValid

namespace Spec.TypeScript

def replayStringUnit (src : Source) (pos stop : Nat) (quote : StringQuote) : Option StringUnit :=
  if pos < stop then
    match stringCharacter src pos quote with
    | .ok (some u) => if u.next ≤ stop then some u else none
    | _ => none
  else none

variable {src : Source} {pos stop : Nat} {quote : StringQuote} {u : StringUnit}

theorem replayStringUnit_some :
    replayStringUnit src pos stop quote = some u ↔
      stringCharacter src pos quote = .ok (some u) ∧ u.next ≤ stop := by
  unfold replayStringUnit
  constructor
  · intro h
    split at h <;> try contradiction
    split at h <;> try contradiction
    next v hv =>
      split at h
      next hb => cases h; exact ⟨hv, hb⟩
      · contradiction
  · rintro ⟨hu, hb⟩
    have hl := Nat.lt_of_lt_of_le (stringCharacter_valid hu).1 hb
    simp [hl, hu, hb]

def replayString (src : Source) (pos stop : Nat) (quote : StringQuote) : Option (List Nat) :=
  if pos = stop then some []
  else
    match _h : replayStringUnit src pos stop quote with
    | none => none
    | some u => (replayString src u.next stop quote).map (u.units ++ ·)
termination_by stop - pos
decreasing_by
  obtain ⟨hu, hb⟩ := replayStringUnit_some.mp _h
  have hl := (stringCharacter_valid hu).1
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hb) hl

theorem StringSteps.replay {us : List StringUnit} (h : StringSteps src quote pos stop us) :
    replayString src pos stop quote = some (us.flatMap StringUnit.units) := by
  induction h with
  | nil => rw [replayString]; simp
  | cons hu rest ih =>
    have hb := Nat.le_trans (Nat.le_add_right _ _) rest.bounds
    have hr := replayStringUnit_some.mpr ⟨hu, hb⟩
    have hn := Nat.ne_of_lt (Nat.lt_of_lt_of_le (stringCharacter_valid hu).1 hb)
    rw [replayString, ite_eq_right hn, hr]
    simp [ih]

theorem replayString_some {value : List Nat} (h : replayString src pos stop quote = some value) :
    ∃ us, StringSteps src quote pos stop us ∧ value = us.flatMap StringUnit.units := by
  fun_induction replayString src pos stop quote generalizing value
  case case1 =>
    cases h
    exact ⟨[], .nil, rfl⟩
  case case2 => contradiction
  case case3 p _ u hu ih =>
    obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨us, hs, rfl⟩ := ih hv
    exact ⟨u :: us, .cons (replayStringUnit_some.mp hu).1 hs, rfl⟩

theorem stringLiteral_replay {s : StringLiteral} (h : stringLiteral src pos = .ok (some s)) :
    replayString src (s.span.start + 1) (s.span.stop - 1) s.quote = some s.value := by
  obtain ⟨start, stop, hs, hv, _, hspan⟩ := stringLiteral_some.mp h
  have he : start = pos + 1 := (matchBytes_bounds hs).1
  rw [hspan]
  exact he ▸ hv.replay

example : replayString [92, 120, 52, 49] 0 3 .single = none := by cbv
example : replayString [92, 120, 52, 49] 0 4 .single = some [65] := by cbv
example : replayString [39] 1 0 .double = none := by cbv
example : replayString [92, 13, 10] 0 2 .double = none := by cbv

end Spec.TypeScript
