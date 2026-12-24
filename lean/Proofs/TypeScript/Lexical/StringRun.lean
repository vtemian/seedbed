import Proofs.TypeScript.Lexical.StringFlags
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string

open Spec.TypeScript

abbrev Summary := Span × Spec.TypeScript.StringQuote × Spec.TypeScript.StringFlags

def specLiteral (s : StringLiteral) : Summary :=
  (specSpan s.span, specQuote s.quote, specFlags s.flags)

def summary (s : Spec.TypeScript.StringLiteral) : Summary :=
  (s.span, s.quote, s.flags)

private def finishRun (start : Nat) (quote : Spec.TypeScript.StringQuote)
    (flags : Spec.TypeScript.StringFlags) :
    Except Diagnostic (List StringUnit × Nat) → Except Diagnostic (Option Summary)
  | .error d => .error d
  | .ok (us, stop) => .ok (some (⟨start, stop + 1⟩, quote, us.foldl StringFlags.add flags))

private theorem scan_string_literal_loop_spec (src : Slice U8) (start : Usize)
    (quote : StringQuote) (pos : Usize) (flags : StringFlags) :
    scan_string_literal_loop src start quote pos flags ⦃ r => specLex (Option.map specLiteral) r =
      finishRun start.val (specQuote quote) (specFlags flags)
        (stringRun (specSource src) pos.val (specQuote quote)) ⦄ := by
  rw [scan_string_literal_loop, stringRun]
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, finishRun]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases opt with
    | none =>
      have hc := stringCharacter_none.mp he.symm
      have hb := (matchBytes_bounds hc).2 (by simp)
      have hm : (specSource src).length ≤ Usize.max := by simp [specSource]
      step as ⟨last, hl⟩
      simp [specLex, finishRun, specLiteral, specSpan, hl]
    | some unit =>
      have hv := stringCharacter_valid he.symm
      step as ⟨acc, ha⟩
      refine WP.spec_mono (scan_string_literal_loop_spec src start quote unit.next acc) ?_
      intro r hr
      rw [hr, ha]
      simp only [specLex, Option.map_some, string_escape.specUnit]
      cases stringRun (specSource src) unit.next.val (specQuote quote) <;> rfl
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hv.1 hv.2.1) hv.1

theorem read_string_spec (src : Slice U8) (pos : Usize) :
    scan_string_literal src pos ⦃ r => specLex (Option.map specLiteral) r =
      (stringLiteral (specSource src) pos.val).map (Option.map summary) ⦄ := by
  unfold scan_string_literal stringLiteral
  step as ⟨head, hh⟩
  rw [← hh]
  cases head with
  | none => simp [specLex, Except.map]
  | some pair =>
    obtain ⟨quote, first⟩ := pair
    refine WP.spec_mono (scan_string_literal_loop_spec src pos quote first ⟨false, false, false⟩) ?_
    intro r hr
    rw [hr]
    simp only [Option.map_some]
    cases stringRun (specSource src) first.val (specQuote quote) with
    | error => rfl
    | ok run =>
      obtain ⟨us, stop⟩ := run
      have hf := Spec.TypeScript.StringLiteral.fold_flags ⟨⟨pos.val, stop + 1⟩, specQuote quote, us⟩
      exact congrArg (fun flags => Except.ok (some (Span.mk pos.val (stop + 1), specQuote quote, flags))) hf

end seedbed_typescript.scanner.string
