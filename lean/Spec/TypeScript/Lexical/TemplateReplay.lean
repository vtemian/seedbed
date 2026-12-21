import Spec.TypeScript.Lexical.TemplateSpans

namespace Spec.TypeScript

def replayTemplateUnit (src : Source) (pos stop : Nat) : Option TemplateUnit :=
  if pos < stop then
    match templateStep src pos true with
    | .ok (.unit u) => if u.next ≤ stop then some u else none
    | _ => none
  else none

variable {src : Source} {pos stop : Nat} {permissive : Bool} {u : TemplateUnit}

theorem templateStep_permissive (h : templateStep src pos permissive = .ok (.unit u)) :
    templateStep src pos true = .ok (.unit u) := by
  cases u <;> simp only [templateStep_unit, templateEscape_none, templateEscape_decoded,
    templateEscape_invalid] at h ⊢ <;> grind

theorem replayTemplateUnit_some :
    replayTemplateUnit src pos stop = some u ↔
      templateStep src pos true = .ok (.unit u) ∧ u.next ≤ stop := by
  unfold replayTemplateUnit
  constructor
  · intro h
    split at h <;> try contradiction
    split at h <;> try contradiction
    next v hv =>
      split at h
      next hb => cases h; exact ⟨hv, hb⟩
      · contradiction
  · rintro ⟨hu, hb⟩
    have hl := Nat.lt_of_lt_of_le (templateStep_valid hu).1 hb
    simp [hl, hu, hb]

def replayTemplate (src : Source) (pos stop : Nat) : Option (List Nat) :=
  if pos = stop then some []
  else
    match _h : replayTemplateUnit src pos stop with
    | none => none
    | some u => (replayTemplate src u.next stop).map (u.units src ++ ·)
termination_by stop - pos
decreasing_by
  obtain ⟨hu, hb⟩ := replayTemplateUnit_some.mp _h
  have hl := (templateStep_valid hu).1
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hb) hl

theorem TemplateSteps.replay {us : List TemplateUnit} (h : TemplateSteps src permissive pos stop us) :
    replayTemplate src pos stop = some (us.flatMap (TemplateUnit.units src)) := by
  induction h with
  | nil => rw [replayTemplate]; simp
  | cons hu rest ih =>
    have hb := Nat.le_trans (Nat.le_add_right _ _) rest.bounds.1
    have hr := replayTemplateUnit_some.mpr ⟨templateStep_permissive hu, hb⟩
    have hn := Nat.ne_of_lt (Nat.lt_of_lt_of_le (templateStep_valid hu).1 hb)
    rw [replayTemplate, ite_eq_right hn, hr]
    simp [ih]

theorem replayTemplate_some {value : List Nat} (h : replayTemplate src pos stop = some value) :
    ∃ us, TemplateSteps src true pos stop us ∧ value = us.flatMap (TemplateUnit.units src) := by
  fun_induction replayTemplate src pos stop generalizing value
  case case1 => cases h; exact ⟨[], .nil, rfl⟩
  case case2 => contradiction
  case case3 p _ u hu ih =>
    obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨us, hs, rfl⟩ := ih hv
    exact ⟨u :: us, .cons (replayTemplateUnit_some.mp hu).1 hs, rfl⟩

theorem templateLiteral_replay {continuation tagged : Bool} {t : TemplateLiteral}
    (h : templateLiteral src pos continuation tagged = .ok (some t)) :
    replayTemplate src t.body.start t.body.stop = some (t.value src) :=
  (templateLiteral_boundary h).2.1.replay

example : replayTemplate [92, 120, 52, 49] 0 3 = none := by decide +kernel
example : replayTemplate [92, 120, 52, 49] 0 4 = some [65] := by decide +kernel
example : replayTemplate [96, 92, 117, 123, 125, 96] 1 5 = some [92, 117, 123, 125] := by decide +kernel
example : replayTemplate [13, 10, 36, 123] 0 2 = some [10] := by decide +kernel

end Spec.TypeScript
