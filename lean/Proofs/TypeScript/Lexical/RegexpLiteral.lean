import Proofs.TypeScript.Lexical.RegexpBody
import Proofs.TypeScript.Lexical.RegexpFlags
import Spec.TypeScript.Lexical.RegexpLiteralValid
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.regexp

open Spec.TypeScript

def specLiteral (r : RegexpLiteral) : Spec.TypeScript.RegexpLiteral :=
  ⟨specSpan r.span, r.close.val⟩

@[step]
theorem opening_spec (src : Slice U8) (pos : Usize) :
    opening src pos ⦃ r => r.map (·.val) = regexpOpen (specSource src) pos.val ⦄ := by
  unfold opening regexpOpen
  step as ⟨first, hf⟩
  rw [← hf]
  cases first with
  | none => simp
  | some start =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    step as ⟨slash, hs⟩
    rw [← hs]
    cases slash with
    | some => simp
    | none =>
      simp
      step as ⟨star, ht⟩
      rw [← ht]
      cases star <;> simp

@[step]
theorem scan_regexp_literal_spec (src : Slice U8) (pos : Usize) :
    scan_regexp_literal src pos ⦃ r =>
      specLex (Option.map specLiteral) r = regexpLiteral (specSource src) pos.val ⦄ := by
  unfold scan_regexp_literal regexpLiteral
  step as ⟨head, hh⟩
  rw [← hh]
  cases head with
  | none => simp [specLex]
  | some start =>
    simp only [Option.map_some]
    step as ⟨body, hb⟩
    rw [← hb]
    cases body with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
    | Ok close =>
      have hc := (regexpBody_ok.mp hb.symm).2
      have hu := (matchBytes_bounds hc).2 (by decide)
      have hm : (specSource src).length ≤ Usize.max := by simp [specSource]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, specLex]
      step as ⟨flags, hf⟩
      step as ⟨last, hl⟩
      rw [hf] at hl
      rw [← hl]
      cases last <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, specLiteral, specSpan]

def Boundary (src : Source) (pos : Nat) (r : Spec.TypeScript.RegexpLiteral) : Prop :=
  r.span.start = pos ∧ pos + 1 < r.close ∧
  regexpOpen src pos = some (pos + 1) ∧
  RegexpSteps (regexpBodyStep src pos) (pos + 1) r.close ∧
  matchBytes src r.close [47] = some (r.close + 1) ∧
  RegexpSteps (regexpFlagStep src) (r.close + 1) r.span.stop ∧
  (∀ q, RegexpSteps (regexpBodyStep src pos) (pos + 1) q → q ≤ r.close) ∧
  (∀ q, RegexpSteps (regexpFlagStep src) (r.close + 1) q → q ≤ r.span.stop) ∧
  Covers src.length pos r.span.stop r.spans ∧
  r.spans.flatMap (·.bytes src) = r.span.bytes src ∧
  r.spans.flatMap (·.bytes src) ++ src.drop r.span.stop = src.drop pos

theorem regexp_literal_boundary (src : Slice U8) (pos : Usize) :
    scan_regexp_literal src pos ⦃ r => ∀ actual, r = .Ok (some actual) →
      Boundary (specSource src) pos.val (specLiteral actual) ⦄ := by
  apply WP.spec_mono (scan_regexp_literal_spec src pos)
  rintro _ he actual rfl
  have h : regexpLiteral (specSource src) pos.val = .ok (some (specLiteral actual)) := he.symm
  obtain ⟨body, close, flags, _⟩ := regexpLiteral_boundary h
  obtain ⟨start, nonempty, _⟩ := regexpLiteral_valid h
  exact ⟨start, nonempty, (regexpLiteral_some.mp h).2.1, body, close, flags,
    fun _ => (regexpLiteral_longest h).1, fun _ => (regexpLiteral_longest h).2,
    regexpLiteral_spans h, regexpLiteral_bytes h, regexpLiteral_rebuild h⟩

end seedbed_typescript.scanner.regexp
