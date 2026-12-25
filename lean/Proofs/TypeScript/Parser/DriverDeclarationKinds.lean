import Proofs.TypeScript.Parser.DriverVariableAhead
import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.FullAccessName
import Spec.TypeScript.Full.StatementStartRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declaration_ahead

open Spec.TypeScript

theorem modifier_eq (k : token.TokenKind) :
    modifier k = ok (Full.statementModifier (specTokenKind k)) := by cases k <;> rfl

theorem exported_eq (k : token.TokenKind) :
    exported k = ok (Full.exportLead (specTokenKind k)) := by cases k <;> rfl

theorem named_eq (ctx : Initial.Context) (x : token.Token) :
    named (full.project ctx) x = ok (Full.namedDeclaration ctx (specToken x)) := by
  simp only [named, yield_expression.preceding_line_break_eq, arrow_probe.name_eq, Std.bind_ok,
    Full.namedDeclaration, show (specToken x).kind = specTokenKind x.kind by rfl]
  cases (specToken x).precedingLineBreak <;> rfl

theorem follows_export_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (x : token.Token) (hm : ctx.mode = specMode mode) :
    follows_export src mode (full.project ctx) x =
      ok (Full.exportDeclarationNext src.spec ctx (specToken x)) := by
  simp only [follows_export, exported_eq, kind_ne, Std.bind_ok, Full.exportDeclarationNext,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show (specToken x).span.stop = x.span.stop.val by rfl,
    show specTokenKind .KwType = .kwType by rfl]
  cases Full.exportLead (specTokenKind x.kind) with
  | true => rfl
  | false =>
    by_cases h : specTokenKind x.kind = .kwType
    case neg => simp [h]
    obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src x.span.stop .Normal mode)
    simp only [specGoal, ← hm] at hs
    simp only [ite_eq_left h, Bool.false_eq_true, ↓reduceIte, eq, ← hs, Std.bind_ok]
    cases item with
    | Err => rfl
    | Ok y =>
      simp only [specScan, named_eq,
        show (specToken y).kind = specTokenKind y.kind by rfl]
      cases Full.exportLead (specTokenKind y.kind) <;> rfl

def Route.ofWord (k : TokenKind) : Route :=
  if k = .kwFunction ∨ k = .kwClass then .Direct
  else if k = .kwType ∨ k = .kwInterface then .Named
  else if k = .kwDeclare then .Ambient
  else if k = .kwExport then .Export
  else if k = .kwEnum ∨ k = .kwConst then .Direct
  else if k = .kwModule ∨ k = .kwNamespace then .Namespace
  else if k = .kwGlobal then .Global
  else if k = .kwImport then .Import
  else .Variable

theorem route_eq (k : token.TokenKind) : route k = ok (Route.ofWord (specTokenKind k)) := by
  simp only [route, kind_eq, Std.bind_ok]
  cases k <;> simp only [Std.bind_ok] <;> rfl

theorem skip_prefix_eq (word next : token.Token) :
    skip_prefix word.kind next = ok (Full.declarationPrefixStep (specToken word) (specToken next)) := by
  have ne : (if specTokenKind next.kind = specTokenKind .KwType then false else true) =
      (specTokenKind next.kind != .kwType) := by
    by_cases h : specTokenKind next.kind = .kwType <;>
      simp [show specTokenKind .KwType = .kwType by rfl, h]
  simp only [skip_prefix, kind_eq, kind_ne, ne, Std.bind_ok, yield_expression.preceding_line_break_eq,
    exported_eq, Full.declarationPrefixStep, show (specToken word).kind = specTokenKind word.kind by rfl,
    show (specToken next).kind = specTokenKind next.kind by rfl]
  cases word.kind <;> simp only [Std.bind_ok] <;> first | rfl |
    (cases (specToken next).precedingLineBreak <;> cases Full.exportLead (specTokenKind next.kind) <;> rfl)

def Route.accepts (src : Full.Read.Input) (ctx : Initial.Context) (pos : Nat) (next : Token) : Route → Bool
  | .Direct => true
  | .Named => Full.namedDeclaration ctx next
  | .Ambient => !next.precedingLineBreak && next.kind == .kwType
  | .Export => Full.exportDeclarationNext src ctx next
  | .Namespace => !next.precedingLineBreak && (Full.arrowName ctx next.kind || next.kind == .stringLiteral)
  | .Global => next.kind == .leftBrace || next.kind == .identifier || next.kind == .kwExport
  | .Import => Full.staticImportStart next
  | .Variable => (Full.variableAhead src ctx pos).isSome

theorem terminal_route (src : Full.Read.Input) (ctx : Initial.Context) (pos : Nat) (word next : Token) :
    Full.declarationTerminal src ctx pos word next =
      Route.accepts src ctx pos next (Route.ofWord word.kind) := by
  rw [Full.declarationTerminal, Route.ofWord]
  repeat' first | rfl | split

private theorem eq (a b : TokenKind) : decide (a = b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem terminal_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (word next : token.Token)
    (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    terminal src mode q word.kind next = ok (Full.declarationTerminal src.spec
      ctx q.pos.val (specToken word) (specToken next)) := by
  rw [terminal, terminal_route]
  simp only [route_eq, Std.bind_ok, hc, show (specToken word).kind = specTokenKind word.kind by rfl]
  cases Route.ofWord (specTokenKind word.kind) with
  | Direct => rfl
  | Named => exact named_eq ctx next
  | Export => exact follows_export_eq src mode ctx next hm
  | Variable =>
    obtain ⟨_, he, rfl⟩ := file.result_of_spec (variable_statement.lead_spec src mode q.pos ctx hm)
    exact he
  | Ambient =>
    simp only [Route.accepts, show (specToken next).kind = specTokenKind next.kind by rfl,
      yield_expression.preceding_line_break_eq, Std.bind_ok, kind_eq, eq]
    cases (specToken next).precedingLineBreak <;> rfl
  | Namespace =>
    simp only [Route.accepts, show (specToken next).kind = specTokenKind next.kind by rfl,
      yield_expression.preceding_line_break_eq, arrow_probe.name_eq, Std.bind_ok, kind_eq, eq]
    cases (specToken next).precedingLineBreak <;>
      cases Full.arrowName ctx (specTokenKind next.kind) <;> rfl
  | Global =>
    simp only [Route.accepts, show (specToken next).kind = specTokenKind next.kind by rfl]
    cases next.kind <;> rfl
  | Import =>
    simp only [Route.accepts, Full.staticImportStart, Full.moduleNameToken,
      seedbed_typescript.parser.named.property_word_eq, Std.bind_ok,
      show (specToken next).kind = specTokenKind next.kind by rfl]
    cases Full.propertyWord (specToken next) with
    | true => rfl
    | false => cases next.kind <;> rfl

end seedbed_typescript.parser.driver.declaration_ahead
