import Proofs.TypeScript.Parser.DriverArrowKind
import Spec.TypeScript.Full.MappedAheadRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped

open Spec.TypeScript

private theorem check_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (pos : Usize) (kind : token.TokenKind) :
    check src mode pos kind =
      ok (Full.mappedCheck src.spec ctx.mode pos.val (specTokenKind kind)) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [check, eq, Std.bind_ok, Full.mappedCheck, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, kind_eq, show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases h : specTokenKind x.kind = specTokenKind kind <;> simp [h]

private theorem name_in_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (pos : Usize) :
    name_in src mode (full.project ctx) pos =
      ok (Full.mappedNameIn src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [name_in, eq, Std.bind_ok, Full.mappedNameIn, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, arrow_probe.name_eq, check_eq src mode ctx hm, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .KwIn = .kwIn by rfl]
    cases Full.arrowName ctx (specTokenKind x.kind) <;> rfl

private theorem bracket_ahead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (pos : Usize) :
    bracket_ahead src mode (full.project ctx) pos =
      ok (Full.mappedBracketAhead src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [bracket_ahead, eq, Std.bind_ok, Full.mappedBracketAhead, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, kind_eq, name_in_eq src mode ctx hm, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .LeftBracket = .leftBracket by rfl]
    by_cases h : specTokenKind x.kind = .leftBracket <;> simp [h]

private theorem lead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (pos : Usize) :
    lead src mode (full.project ctx) pos = ok (Full.mappedLead src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [lead, eq, Std.bind_ok, Full.mappedLead, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, kind_eq, check_eq src mode ctx hm, bracket_ahead_eq src mode ctx hm,
      name_in_eq src mode ctx hm, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .Plus = .plus by rfl, show specTokenKind .Minus = .minus by rfl,
      show specTokenKind .KwReadonly = .kwReadonly by rfl,
      show specTokenKind .LeftBracket = .leftBracket by rfl]
    by_cases p : specTokenKind x.kind = .plus
    · simp [p]
    by_cases m : specTokenKind x.kind = .minus
    · simp [m]
    by_cases ro : specTokenKind x.kind = .kwReadonly
    · simp [ro]
    by_cases b : specTokenKind x.kind = .leftBracket <;> simp [p, m, ro, b]

theorem opening_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    opening src mode q ⦃ r => r.map specToken =
      Full.mappedOpening src.spec ctx q.pos.val ⦄ := by
  unfold opening Full.mappedOpening
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok left =>
    simp only [specScan, hc, kind_eq, lead_eq src mode ctx hm, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show (specToken left).span.stop = left.span.stop.val by rfl,
      show specTokenKind .LeftBrace = .leftBrace by rfl]
    by_cases h : specTokenKind left.kind = .leftBrace
    · cases Full.mappedLead src.spec ctx left.span.stop.val <;> simp [h]
    · simp [h]

end seedbed_typescript.parser.driver.mapped
