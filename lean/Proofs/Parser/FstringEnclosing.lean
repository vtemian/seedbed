import Proofs.Parser.FstringFieldHelpers
import Proofs.Parser.Bridge
import Proofs.Parser.StringRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tokenkind_eq_Colon (a : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a .Colon ⦃ r => r = true ↔ a = .Colon ⦄ := by
  simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok]
  cases a <;> simp [token.TokenKind.read_discriminant]

theorem tokenkind_eq_FstringEnd (a : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a .FstringEnd ⦃ r => r = true ↔ a = .FstringEnd ⦄ := by
  simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok]
  cases a <;> simp [token.TokenKind.read_discriminant]

theorem tokenkind_eq_TstringEnd (a : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a .TstringEnd ⦃ r => r = true ↔ a = .TstringEnd ⦄ := by
  simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok]
  cases a <;> simp [token.TokenKind.read_discriminant]

theorem tokenkind_eq_FstringStart (a : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a .FstringStart ⦃ r => r = true ↔ a = .FstringStart ⦄ := by
  simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok]
  cases a <;> simp [token.TokenKind.read_discriminant]

theorem tokenkind_eq_TstringStart (a : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq a .TstringStart ⦃ r => r = true ↔ a = .TstringStart ⦄ := by
  simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok]
  cases a <;> simp [token.TokenKind.read_discriminant]

theorem is_string_end_eq (k : token.TokenKind) :
    string.is_string_end k ⦃ r => r = true ↔ (k = .FstringEnd ∨ k = .TstringEnd) ⦄ := by
  unfold string.is_string_end
  step with tokenkind_eq_FstringEnd k as ⟨b, hb⟩
  split
  · simp_all
  · step with tokenkind_eq_TstringEnd k as ⟨b2, hb2⟩
    simp_all

theorem is_string_start_eq (k : token.TokenKind) :
    string.is_string_start k ⦃ r => r = true ↔ (k = .FstringStart ∨ k = .TstringStart) ⦄ := by
  unfold string.is_string_start
  step with tokenkind_eq_FstringStart k as ⟨b, hb⟩
  split
  · simp_all
  · step with tokenkind_eq_TstringStart k as ⟨b2, hb2⟩
    simp_all

end seedbed_python.parser
