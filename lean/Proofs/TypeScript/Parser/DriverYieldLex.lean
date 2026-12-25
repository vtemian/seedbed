import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.NameRole
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
import Proofs.TypeScript.Lexical.LineBreak
import Spec.TypeScript.Full.YieldRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.yield_expression

open Spec.TypeScript

theorem preceding_line_break_eq (x : token.Token) :
    x.preceding_line_break = ok (specToken x).precedingLineBreak := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (token.Token.preceding_line_break_spec x)
  exact eq

theorem same_line_operand_eq (x : token.Token) :
    same_line_operand x = ok (Full.sameLineOperand (specToken x)) := by
  have role : name_role.NameRole.Property.accepts x.kind =
      ok (Initial.NameRole.property.accepts (specTokenKind x.kind)) := by
    obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Property x.kind)
    exact eq
  simp only [same_line_operand, preceding_line_break_eq, role, Std.bind_ok, Full.sameLineOperand,
    show (specToken x).kind = specTokenKind x.kind by rfl]
  cases (specToken x).precedingLineBreak
  · cases Initial.NameRole.property.accepts (specTokenKind x.kind)
    · cases x.kind <;> rfl
    · rfl
  · rfl

theorem binary_lead_eq (ctx : Initial.Context) (k : token.TokenKind) :
    binary_lead ctx.flags.allowIn k = ok (Full.binaryLead ctx (specTokenKind k)) := by
  simp only [binary_lead, kind_eq, Std.bind_ok, decide_eq_true_eq]
  cases k <;> rfl

private theorem or_result (a b : Bool) : (if a then ok true else ok b) = ok (a || b) := by
  cases a <;> rfl

theorem expression_lead_eq (ctx : Initial.Context) (k : token.TokenKind) :
    expression_lead ctx.flags.allowIn k = ok (Full.expressionLead ctx (specTokenKind k)) := by
  have role : name_role.NameRole.Ordinary.accepts k =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind k)) := by
    obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary k)
    exact eq
  simp only [expression_lead, role, binary_lead_eq ctx, Std.bind_ok, or_result]
  cases k <;> simp only [expression_atom, Std.bind_ok, Bool.true_or, Bool.false_or] <;> rfl

theorem expression_start_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (next : token.Token) (hm : ctx.mode = specMode mode) :
    expression_start src mode ctx.flags.allowIn next =
      ok (Full.startsExpressionAt src.spec ctx (specToken next)) := by
  simp only [expression_start, kind_ne, Std.bind_ok,
    show specTokenKind .KwImport = .kwImport by rfl]
  by_cases hk : specTokenKind next.kind = .kwImport
  case neg =>
    rw [Full.startsExpressionAt_other (t := specToken next) hk]
    simp only [ite_eq_right hk, ↓reduceIte]
    exact expression_lead_eq ctx next.kind
  rw [Full.startsExpressionAt_import (t := specToken next) hk]
  obtain ⟨item, hi, hs⟩ := file.result_of_spec (reader.scan_doc_spec src next.span.stop .Normal mode)
  simp only [specGoal] at hs
  simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, hi, Std.bind_ok, hm,
    show (specToken next).span.stop = next.span.stop.val by rfl, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
    cases x.kind <;> rfl

end seedbed_typescript.parser.driver.yield_expression
