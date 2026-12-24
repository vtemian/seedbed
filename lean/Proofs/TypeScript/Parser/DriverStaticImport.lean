import Proofs.TypeScript.Parser.DriverModuleStatement
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.FullImportPhase
import Spec.TypeScript.Full.StaticImportRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.static_import

open Spec.TypeScript

private theorem allowed_eq (x : token.Token) :
    allowed x.kind = ok (Full.staticImportStart (specToken x)) := by
  have beq (a b : TokenKind) : decide (a = b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [allowed, named.property_word_eq, Full.staticImportStart, Full.moduleNameToken,
    kind_eq, beq, Std.bind_ok, show specTokenKind .StringLiteral = .stringLiteral by rfl,
    show specTokenKind .Star = .star by rfl, show specTokenKind .LeftBrace = .leftBrace by rfl,
    show (specToken x).kind = specTokenKind x.kind by rfl]
  cases Full.propertyWord (specToken x) <;> cases (specTokenKind x.kind == .stringLiteral) <;>
    cases (specTokenKind x.kind == .star) <;> rfl

def Valid (src : Source) (ctx : Initial.Context) (_ : full.Parser) (pair : text.Span × token.Token)
    (value : Token × Token) (stop : Nat) : Prop :=
  value.1.span = specSpan pair.1 ∧ value.2 = specToken pair.2 ∧ stop = pair.1.stop.val ∧
  pair.1.start.val ≤ pair.1.stop.val ∧ pair.1.stop.val ≤ src.length ∧
  Initial.scan src pair.1.stop.val .normal ctx.mode = .ok (specToken pair.2)

theorem read_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) :
    read src s q ⦃ r out => full.Post (Valid (specSource src) ctx) s r out
      (Full.staticImportReply (specSource src) ctx q.pos.val) ⦄ := by
  rw [read, Full.staticImportReply]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro head hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases head with
  | Err =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok kw =>
    simp only [specScan, kind_ne, Std.bind_ok, show specTokenKind .KwImport = .kwImport by rfl,
      show specTokenKind kw.kind = (specToken kw).kind by rfl]
    by_cases hk : (specToken kw).kind = .kwImport
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, hc, type_word.invalid_escape_eq,
      Std.bind_ok]
    split
    · rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    apply WP.spec_bind (scanner.scan_correct src kw.span.stop .Normal s.mode)
    intro next hn
    simp only [specGoal, ← hm] at hn
    rw [show (specToken kw).span.stop = kw.span.stop.val by rfl, ← hn]
    cases next with
    | Err =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok first =>
      simp only [allowed_eq, Std.bind_ok, specScan]
      cases Full.staticImportStart (specToken first)
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      step with trace.Trace.trace_push_spec s.log kw h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      have limits := primary.scanned_bounds (x := kw) hs.symm
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      exact ⟨full.Extends.append_log hv ht, _, _, _, rfl,
        ⟨rfl, rfl, rfl, limits.1, limits.2, hn.symm⟩, by simp [ht]⟩

end seedbed_typescript.parser.driver.static_import
