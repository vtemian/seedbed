import Spec.TypeScript.Lexical.TemplateLiteral

namespace Spec.TypeScript

private theorem templateRun_result (src : Source) (pos : Nat) (permissive : Bool) :
    match templateRun src pos permissive with
    | .ok (us, delimiter, stop) =>
      ∃ last, TemplateSteps src permissive pos last us ∧ matchBytes src last delimiter.bytes = some stop
    | .error d =>
      ∃ last us, TemplateSteps src permissive pos last us ∧ templateStep src last permissive = .error d := by
  fun_induction templateRun src pos permissive
  case case1 p d he => exact ⟨p, [], .nil, he⟩
  case case2 p delimiter stop hd => exact ⟨p, .nil, templateStep_finish.mp hd⟩
  case case3 p u hu d hr ih =>
    rw [hr] at ih
    obtain ⟨last, us, hs, he⟩ := ih
    exact ⟨last, u :: us, .cons hu hs, he⟩
  case case4 p u hu us delimiter stop hr ih =>
    rw [hr] at ih
    obtain ⟨last, hs, hd⟩ := ih
    exact ⟨last, .cons hu hs, hd⟩

variable {src : Source} {pos : Nat} {permissive : Bool}

theorem templateRun_ok {us : List TemplateUnit} {delimiter : TemplateDelimiter} {stop : Nat} :
    templateRun src pos permissive = .ok (us, delimiter, stop) ↔
      ∃ last, TemplateSteps src permissive pos last us ∧
        matchBytes src last delimiter.bytes = some stop := by
  constructor
  · intro h
    have hr := templateRun_result src pos permissive
    rw [h] at hr
    exact hr
  · rintro ⟨last, hs, hd⟩
    induction hs with
    | nil => rw [templateRun, (templateStep_finish (tagged := permissive)).mpr hd]
    | cons hu _ ih => rw [templateRun, hu]; simp [ih hd]

theorem templateRun_error {d : Diagnostic} :
    templateRun src pos permissive = .error d ↔
      ∃ last us, TemplateSteps src permissive pos last us ∧
        templateStep src last permissive = .error d := by
  constructor
  · intro h
    have hr := templateRun_result src pos permissive
    rw [h] at hr
    exact hr
  · rintro ⟨last, us, hs, he⟩
    induction hs with
    | nil => rw [templateRun, he]
    | cons hu _ ih => rw [templateRun, hu]; simp [ih he]

end Spec.TypeScript
