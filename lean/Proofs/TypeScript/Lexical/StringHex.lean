import Proofs.TypeScript.Lexical.HexRun
import Proofs.TypeScript.Lexical.Literal
import Proofs.TypeScript.Lexical.StringUnit
import Spec.TypeScript.Lexical.StringHex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string_escape

@[step]
theorem fixed_hex_spec (src : Slice U8) (start width : Usize) (kind : StringUnitKind) :
    fixed_hex src start width kind ⦃ r =>
      specLex (Option.map specUnit) r =
        Spec.TypeScript.fixedHex (specSource src) start.val width.val (specKind kind) ⦄ := by
  unfold fixed_hex Spec.TypeScript.fixedHex
  step as ⟨run, hr⟩
  rw [← hr]
  cases run with
  | none => simp [specLex, specLexError]
  | some digits =>
    obtain ⟨ds, _, _, _, hn, _⟩ := Spec.TypeScript.hexDigits_value hr.symm
    dsimp only [escape.specHex] at hn
    have hb : start.val ≤ digits.next.val := hn.symm ▸ Nat.le_add_right _ _
    step as ⟨count, hc⟩
    simp [escape.specHex, UScalar.eq_equiv, hc]
    split <;> simp [specLex, specLexError, specUnit]

@[step]
theorem scan_hex_escape_spec (src : Slice U8) (pos : Usize) :
    scan_hex_escape src pos ⦃ r =>
      specLex (Option.map specUnit) r = Spec.TypeScript.hexEscape (specSource src) pos.val ⦄ := by
  unfold scan_hex_escape Spec.TypeScript.hexEscape
  step as ⟨pair, hp⟩
  rw [← hp]
  cases pair with
  | none => simp [specLex]
  | some start => exact fixed_hex_spec src start 2#usize .Hex

end seedbed_typescript.scanner.string_escape
