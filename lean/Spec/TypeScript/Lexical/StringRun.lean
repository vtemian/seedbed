import Spec.TypeScript.Lexical.StringLiteral

namespace Spec.TypeScript

private theorem stringRun_result (src : Source) (pos : Nat) (quote : StringQuote) :
    match stringRun src pos quote with
    | .ok (us, stop) =>
      StringSteps src quote pos stop us ∧ stringCharacter src stop quote = .ok none
    | .error d =>
      ∃ stop us, StringSteps src quote pos stop us ∧ stringCharacter src stop quote = .error d := by
  fun_induction stringRun src pos quote
  case case1 p d he => exact ⟨p, [], .nil, he⟩
  case case2 p he => exact ⟨.nil, he⟩
  case case3 p u hu d hr ih =>
    rw [hr] at ih
    obtain ⟨stop, us, hs, he⟩ := ih
    exact ⟨stop, u :: us, .cons hu hs, he⟩
  case case4 p u hu us stop hr ih =>
    rw [hr] at ih
    exact ⟨.cons hu ih.1, ih.2⟩

variable {src : Source} {pos stop : Nat} {quote : StringQuote}

theorem stringRun_ok {us : List StringUnit} :
    stringRun src pos quote = .ok (us, stop) ↔
      StringSteps src quote pos stop us ∧ stringCharacter src stop quote = .ok none := by
  constructor
  · intro h
    have hr := stringRun_result src pos quote
    rw [h] at hr
    exact hr
  · rintro ⟨hs, he⟩
    induction hs with
    | nil => rw [stringRun, he]
    | cons hu _ ih => rw [stringRun, hu]; simp [ih he]

theorem stringRun_error {d : Diagnostic} :
    stringRun src pos quote = .error d ↔
      ∃ stop us, StringSteps src quote pos stop us ∧ stringCharacter src stop quote = .error d := by
  constructor
  · intro h
    have hr := stringRun_result src pos quote
    rw [h] at hr
    exact hr
  · rintro ⟨stop, us, hs, he⟩
    induction hs with
    | nil => rw [stringRun, he]
    | cons hu _ ih => rw [stringRun, hu]; simp [ih he]

end Spec.TypeScript
