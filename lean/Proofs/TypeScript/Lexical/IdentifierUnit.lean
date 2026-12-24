import Proofs.TypeScript.Lexical.Escape
import Proofs.TypeScript.Lexical.IdentifierClass
import Proofs.TypeScript.Lexical.ReadCharacter
import Spec.TypeScript.Lexical.IdentifierUnit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.identifier

open Spec.TypeScript

def specUnit (u : IdentifierUnit) : Spec.TypeScript.IdentifierUnit :=
  ⟨u.value.val, u.next.val, u.escape.map escape.specForm⟩

def specAccept : Place → Nat → Bool
  | .Start => identifierStartCode
  | .Part => identifierPartCode

@[step]
theorem accepts_spec (place : Place) (value : U32) :
    accepts place value ⦃ r => r = specAccept place value.val ⦄ := by
  cases place with
  | Start => exact is_identifier_start_spec value
  | Part => exact is_identifier_part_spec value

@[step]
theorem escaped_unit_spec (src : Slice U8) (pos : Usize) (place : Place) :
    escaped_unit src pos place ⦃ r =>
      specLex (Option.map specUnit) r = escapedUnit (specAccept place) (specSource src) pos.val ⦄ := by
  unfold escaped_unit escapedUnit
  step as ⟨head, hh⟩
  rw [← hh]
  cases head with
  | none => simp [specLex]
  | some pair =>
    obtain ⟨form, digits⟩ := pair
    step as ⟨b, hb⟩
    simp only [Option.map_some, escape.specHead, escape.specHex, ← hb]
    split
    · step as ⟨entry, he⟩
      simp only [escape.specHex] at he
      rw [← he]
      cases entry with
      | none =>
        have hl : (specSource src).length = src.length := by simp [specSource]
        by_cases h : digits.next = src.len
        · simp [h, specLex, specLexError, hl]
        · have hv : digits.next.val ≠ src.length := by scalar_tac
          simp [h, specLex, specLexError, hl, hv]
      | some e => simp [specLex, specUnit, escape.specEscape]
    · simp [specLex]

@[step]
theorem identifier_unit_spec (src : Slice U8) (pos : Usize) (place : Place) :
    identifier_unit src pos place ⦃ r =>
      specLex (Option.map specUnit) r = identifierUnit (specAccept place) (specSource src) pos.val ⦄ := by
  unfold identifier_unit identifierUnit
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, utf8.specCharacter]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    cases opt with
    | none => simp [specLex, utf8.specCharacter]
    | some s =>
      simp [utf8.specCharacter]
      split
      · rw [ite_eq_left (show s.value.val = 92 by scalar_tac)]
        exact escaped_unit_spec src pos place
      · rw [ite_eq_right (show s.value.val ≠ 92 by scalar_tac)]
        step as ⟨b, hb⟩
        rw [← hb]
        cases b <;> simp [specLex, specUnit]

@[step]
theorem scan_identifier_start_spec (src : Slice U8) (pos : Usize) :
    scan_identifier_start src pos ⦃ r =>
      specLex (Option.map specUnit) r = identifierStart (specSource src) pos.val ⦄ :=
  identifier_unit_spec src pos .Start

@[step]
theorem scan_identifier_part_spec (src : Slice U8) (pos : Usize) :
    scan_identifier_part src pos ⦃ r =>
      specLex (Option.map specUnit) r = identifierPart (specSource src) pos.val ⦄ :=
  identifier_unit_spec src pos .Part

end seedbed_typescript.scanner.identifier
