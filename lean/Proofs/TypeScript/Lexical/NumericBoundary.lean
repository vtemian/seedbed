import Proofs.TypeScript.Lexical.Name
import Spec.TypeScript.Lexical.NumericBoundary
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.number

open Spec.TypeScript

@[step]
theorem numeric_boundary_spec (src : Slice U8) (pos stop : Usize) (scientific : Bool) :
    numeric_boundary src pos stop scientific ⦃ r =>
      r.map specLexError = numericBoundary (specSource src) pos.val stop.val scientific ⦄ := by
  unfold numeric_boundary numericBoundary
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | none => simp
  | some first =>
    simp [specByteStep, u8_eq_iff]
    split
    · simp
    step with name.scan_identifier_name_spec src stop as ⟨result, hp⟩
    have hr := hp.1
    cases hn : identifierName (specSource src) stop.val with
    | error d =>
      cases result <;> simp [hn, specLex, Except.map] at hr ⊢
      exact hr
    | ok opt =>
      cases result with
      | Err => simp [hn, specLex, Except.map] at hr
      | Ok out =>
        cases out <;> cases opt <;> simp [hn, specLex, Except.map] at hr ⊢
        rename_i actual n
        have hstop : actual.span.stop.val = n.span.stop :=
          congrArg (fun s : name.Summary => s.1.stop) hr
        simp [UScalar.eq_equiv, hstop]
        split_ifs <;> simp_all [specLexError]

end seedbed_typescript.scanner.number
