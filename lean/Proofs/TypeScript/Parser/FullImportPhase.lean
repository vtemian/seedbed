import Proofs.TypeScript.Parser.FullNames
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Full.ReadImportClauseRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.clause

open Spec.TypeScript

private theorem normal_scan (src : reader.Input) (pos : Usize) (mode : token.Mode) :
    ∃ r, reader.scan src pos .Normal mode = ok r ∧
      specScan r = Initial.Doc.Reader.scan ⟨(specMode mode), src.spec.entry⟩ src.spec.bytes pos.val .normal :=
  file.result_of_spec (reader.scan_spec src pos .Normal mode)

private theorem kind_bool (a b : TokenKind) : decide (a = b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem type_ahead_eq (src : reader.Input) (pos : Usize) (mode : token.Mode)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    type_ahead src pos mode (full.project ctx) =
      ok (Full.Read.typePhaseAhead src.spec ctx pos.val) := by
  obtain ⟨item, hi, hs⟩ := normal_scan src pos mode
  rw [type_ahead, hi, Full.Read.typePhaseAhead, hm, ← hs]
  cases item with
  | Err => simp only [Std.bind_ok, specScan]
  | Ok x =>
    simp only [Std.bind_ok, specScan, kind_eq x.kind .KwFrom, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .KwFrom = .kwFrom by rfl]
    by_cases hf : specTokenKind x.kind = .kwFrom
    · obtain ⟨second, hr, hn⟩ := normal_scan src x.span.stop mode
      simp only [ite_eq_left hf]
      rw [hr, ← hn]
      cases second with
      | Err => simp only [Std.bind_ok, specScan]
      | Ok y =>
        simp only [Std.bind_ok, specScan, kind_eq, kind_bool,
          show (specToken y).kind = specTokenKind y.kind by rfl,
          show specTokenKind .KwFrom = .kwFrom by rfl,
          show specTokenKind .Equal = .equal by rfl]
        cases (specTokenKind y.kind == .kwFrom) <;> rfl
    have role : name_role.NameRole.Ordinary.accepts x.kind =
        ok (Initial.NameRole.ordinary.accepts (specTokenKind x.kind)) := by
      obtain ⟨_, hr, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary x.kind)
      exact hr
    simp only [ite_eq_right hf, role, primary.permits_reference_eq, Std.bind_ok,
      kind_eq, kind_bool, Full.typeParameterName,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Star = .star by rfl, show specTokenKind .LeftBrace = .leftBrace by rfl]
    cases Initial.NameRole.ordinary.accepts (specTokenKind x.kind) <;>
      cases ctx.permitsReference (specTokenKind x.kind) <;>
      cases (specTokenKind x.kind == .star) <;> rfl

private theorem defer_ahead_eq (src : reader.Input) (pos : Usize) (mode : token.Mode) :
    defer_ahead src pos mode =
      ok (Full.Read.deferPhaseAhead src.spec (specMode mode) pos.val) := by
  obtain ⟨item, hi, hs⟩ := normal_scan src pos mode
  rw [defer_ahead, hi, Full.Read.deferPhaseAhead, ← hs]
  cases item with
  | Err => simp only [Std.bind_ok, specScan]
  | Ok x =>
    simp only [Std.bind_ok, specScan, kind_eq, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .KwFrom = .kwFrom by rfl]
    by_cases hf : specTokenKind x.kind = .kwFrom
    · obtain ⟨second, hr, hn⟩ := normal_scan src x.span.stop mode
      simp only [ite_eq_left hf]
      rw [hr, ← hn]
      cases second with
      | Err => simp only [Std.bind_ok, specScan]
      | Ok y =>
        simp only [Std.bind_ok, specScan, kind_ne,
          show (specToken y).kind = specTokenKind y.kind by rfl,
          show specTokenKind .StringLiteral = .stringLiteral by rfl]
        by_cases hy : specTokenKind y.kind = .stringLiteral <;> simp [hy]
    simp only [ite_eq_right hf, kind_ne, Std.bind_ok,
      show specTokenKind .Comma = .comma by rfl, show specTokenKind .Equal = .equal by rfl]
    by_cases hc : specTokenKind x.kind = .comma
    · simp [hc]
    by_cases he : specTokenKind x.kind = .equal
    · simp [he]
    · simp [hc, he]

theorem read_import_phase_eq (src : reader.Input) (mode : token.Mode) (ctx : Initial.Context)
    (first : token.Token) (hm : ctx.mode = specMode mode) :
    read_import_phase src mode (full.project ctx) first =
      ok (full.projectPhase (Full.Read.selectImportPhase src.spec ctx (specToken first))) := by
  simp only [read_import_phase, Full.Read.selectImportPhase, kind_eq, Std.bind_ok, decide_eq_true_eq,
    type_ahead_eq src first.span.stop mode ctx hm, defer_ahead_eq, hm,
    show (specToken first).kind = specTokenKind first.kind by rfl,
    show (specToken first).span.stop = first.span.stop.val by rfl,
    show specTokenKind .KwType = .kwType by rfl, show specTokenKind .KwDefer = .kwDefer by rfl]
  by_cases ht : specTokenKind first.kind = .kwType
  · cases Full.Read.typePhaseAhead src.spec ctx first.span.stop.val <;> simp [ht, full.projectPhase]
  simp only [ite_eq_right ht]
  by_cases hd : specTokenKind first.kind = .kwDefer
  · cases Full.Read.deferPhaseAhead src.spec (specMode mode) first.span.stop.val <;>
      simp [hd, full.projectPhase]
  · simp [hd, full.projectPhase]

theorem import_phase_eq (src : Slice U8) (mode : token.Mode) (ctx : Initial.Context)
    (first : token.Token) (hm : ctx.mode = specMode mode) :
    import_phase src mode (full.project ctx) first =
      ok (full.projectPhase (Full.selectImportPhase (specSource src) ctx (specToken first))) := by
  rw [import_phase, read_import_phase_eq ⟨src, none⟩ mode ctx first hm]
  simp only [Full.Read.selectImportPhase, Full.Read.typePhaseAhead, Full.Read.deferPhaseAhead,
    reader.Input.spec, Option.map_none, Initial.Doc.scan_plain, Full.selectImportPhase,
    Full.typePhaseAhead, Full.deferPhaseAhead]
  rfl

end seedbed_typescript.parser.clause
