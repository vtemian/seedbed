import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript scanner.utf8

theorem malformed_utf8 (src : Slice U8) (mode : token.Mode) (pos : Nat)
    (hprefix : Utf8Prefix (specSource src) 0 pos)
    (bad : sourceCharacter (specSource src) pos = .error ⟨.invalidUtf8, pos⟩) :
    ∃ p : Usize, p.val = pos ∧
      parse src mode = ok (.Err (.Lexical (.InvalidUtf8 p))) ∧
      checked.parse_checked src mode = ok (.Err (.Parse (.Lexical (.InvalidUtf8 p)))) := by
  have fail : validateUtf8 (specSource src) 0 = some ⟨.invalidUtf8, pos⟩ :=
    validateUtf8_error.mpr ⟨hprefix, bad⟩
  obtain ⟨r, hr, hv⟩ := result_of_spec (validate_utf8_spec src 0#usize)
  change specValidation r = validateUtf8 (specSource src) 0 at hv
  rw [fail] at hv
  obtain ⟨p, hp, he⟩ : ∃ p : Usize, p.val = pos ∧ r = .Err (.InvalidUtf8 p) := by
    cases r with
    | Ok => contradiction
    | Err e =>
      cases e <;> simp [specValidation, specLexError] at hv
      exact ⟨_, hv, rfl⟩
  obtain ⟨s, hs, _⟩ := result_of_spec (Parser.parser_empty_spec mode)
  rw [he] at hr
  have h : parse src mode = ok (.Err (.Lexical (.InvalidUtf8 p))) := by
    simp [parse, hs, run_file, hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  exact ⟨p, hp, h, by simp [checked.parse_checked, h]⟩

end seedbed_typescript.parser.file
