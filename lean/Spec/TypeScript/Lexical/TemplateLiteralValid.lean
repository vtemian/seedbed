import Spec.TypeScript.Lexical.TemplateRun

namespace Spec.TypeScript

variable {src : Source} {pos stop : Nat} {continuation tagged : Bool} {t : TemplateLiteral}

theorem templateLiteral_none :
    templateLiteral src pos continuation tagged = .ok none ↔
      templateStart src pos continuation = none := by
  unfold templateLiteral
  grind

theorem templateLiteral_some : templateLiteral src pos continuation tagged = .ok (some t) ↔
    t.span.start = pos ∧ t.continuation = continuation ∧
    templateStart src pos continuation = some (pos + 1) ∧
    templateRun src (pos + 1) (!continuation || tagged) = .ok (t.characters, t.delimiter, t.span.stop) ∧
    (tagged = true ∨ t.characters.findSome? TemplateUnit.issue = none) := by
  constructor
  · intro h
    unfold templateLiteral at h
    split at h
    · cases h
    next start hs =>
      have hw : start = pos + 1 := (matchBytes_bounds hs).1
      subst start
      split at h
      · contradiction
      next us delimiter stop hr =>
        split at h
        · contradiction
        next he =>
          cases h
          exact ⟨rfl, rfl, hs, hr, by cases tagged <;> simp_all⟩
  · obtain ⟨⟨first, last⟩, cont, delimiter, us⟩ := t
    rintro ⟨rfl, rfl, hs, hr, he⟩
    have hi : (if tagged then none else us.findSome? TemplateUnit.issue) = none := by
      rcases he with ht | h
      · simp [ht]
      · simp [h]
    simp only [templateLiteral, hs, hr, hi]

theorem templateLiteral_error {d : Diagnostic} :
    templateLiteral src pos continuation tagged = .error d ↔
      ∃ start, templateStart src pos continuation = some start ∧
        (templateRun src start (!continuation || tagged) = .error d ∨
         tagged = false ∧ ∃ us delimiter stop,
           templateRun src start (!continuation || tagged) = .ok (us, delimiter, stop) ∧
           us.findSome? TemplateUnit.issue = some d) := by
  unfold templateLiteral
  cases hs : templateStart src pos continuation with
  | none => simp
  | some start =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hr : templateRun src start (!continuation || tagged) with
    | error err => simp
    | ok run =>
      obtain ⟨us, delimiter, stop⟩ := run
      cases tagged <;> cases us.findSome? TemplateUnit.issue <;> simp <;> grind

theorem TemplateSteps.bounds {us : List TemplateUnit} (h : TemplateSteps src tagged pos stop us) :
    pos + us.length ≤ stop ∧ ∀ b ∈ us.flatMap (TemplateUnit.units src), b < 0x10000 := by
  induction h with
  | nil => simp
  | cons hu _ ih =>
    obtain ⟨hl, _, hv⟩ := templateStep_valid hu
    refine ⟨by simp; grind, ?_⟩
    intro b hb
    rw [List.flatMap_cons, List.mem_append] at hb
    exact hb.elim (hv b) (ih.2 b)

theorem templateLiteral_valid (h : templateLiteral src pos continuation tagged = .ok (some t)) :
    t.span.start = pos ∧ pos + 2 + t.characters.length ≤ t.span.stop ∧
    t.span.stop ≤ src.length ∧ ∀ b ∈ t.value src, b < 0x10000 := by
  obtain ⟨hs, _, _, hr, _⟩ := templateLiteral_some.mp h
  obtain ⟨last, steps, he⟩ := templateRun_ok.mp hr
  obtain ⟨hl, hv⟩ := steps.bounds
  obtain ⟨hw, hh⟩ := matchBytes_bounds he
  have hn : t.delimiter.bytes ≠ [] := by cases t.delimiter <;> decide
  have hp := List.length_pos_iff.mpr hn
  exact ⟨hs, by grind, hh hn, hv⟩

end Spec.TypeScript
