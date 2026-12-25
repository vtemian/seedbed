import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.DriverMalformedLead
import Proofs.TypeScript.Parser.DriverYieldLex
import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.FullTypeWrapper
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_ahead

open Spec.TypeScript

theorem argument_lead_eq (ctx : Initial.Context) (k : token.TokenKind) :
    argument_lead (full.project ctx) k = ok (Full.typeArgumentLead ctx (specTokenKind k)) := by
  cases k <;> simp only [argument_lead, arrow_probe.name_eq, Std.bind_ok] <;> rfl

theorem lead_eq (ctx : Initial.Context) (k : token.TokenKind) (grouped : Bool) :
    lead (full.project ctx) k grouped = ok
      (if grouped then Full.parenthesizedTypeLead ctx (specTokenKind k)
        else Full.typeArgumentLead ctx (specTokenKind k)) := by
  cases grouped <;> cases k <;> simp only [lead, argument_lead_eq, Std.bind_ok] <;> rfl

theorem starts_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (first : token.Token) (grouped : Bool) (hm : ctx.mode = specMode mode) :
    starts src mode (full.project ctx) first grouped =
      ok (Full.typeLeadAt src.spec ctx grouped (specToken first)) := by
  obtain ⟨_, number, rfl⟩ := file.result_of_spec
    (literal_type.read_number_ahead_spec src first.span.stop mode)
  simp only [Full.Read.probe, ← hm] at number
  simp only [starts, lead_eq, kind_eq, Std.bind_ok, decide_eq_true_eq, number, Full.typeLeadAt,
    show (specToken first).kind = specTokenKind first.kind by rfl,
    show (specToken first).span.stop = first.span.stop.val by rfl,
    show specTokenKind .Minus = .minus by rfl]
  cases (if grouped then Full.parenthesizedTypeLead ctx (specTokenKind first.kind)
    else Full.typeArgumentLead ctx (specTokenKind first.kind)) with
  | true => rfl
  | false =>
    by_cases minus : specTokenKind first.kind = .minus <;> simp [minus]

theorem group_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context) (pos : Usize)
    (fuel : Nat) (hm : ctx.mode = specMode mode) (hp : pos.val ≤ src.spec.bytes.length)
    (enough : src.spec.bytes.length - pos.val < fuel) :
    group src mode (full.project ctx) pos ⦃ r =>
      r = Full.groupedLeadAt src.spec ctx pos.val fuel ⦄ := by
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel recur =>
    rw [group, group_loop, Full.groupedLeadAt]
    apply WP.spec_bind (reader.scan_doc_spec src pos .Normal mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err e => exact malformed_spec src mode pos e true hm hp hs.symm
    | Ok first =>
      have seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal =
          .ok (specToken first) := hs.symm
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken first).kind = specTokenKind first.kind by rfl,
        show specTokenKind .LeftParen = .leftParen by rfl]
      by_cases hk : specTokenKind first.kind = .leftParen
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte, starts_eq src mode ctx first true hm, WP.spec_ok]
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      exact recur first.span.stop (reader.scan_valid seen).1.1.bounds.2
        (Full.groupedLead_remaining (src := src.spec) (ctx := ctx) seen hk enough)

theorem ahead_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (first : token.Token) (hm : ctx.mode = specMode mode)
    (hp : first.span.stop.val ≤ src.spec.bytes.length) :
    ahead src mode (full.project ctx) first ⦃ r =>
      r = Full.typeAheadAt src.spec ctx (specToken first) ⦄ := by
  simp only [ahead, kind_eq, Std.bind_ok, decide_eq_true_eq, Full.typeAheadAt,
    show (specToken first).kind = specTokenKind first.kind by rfl,
    show specTokenKind .LeftParen = .leftParen by rfl]
  by_cases hk : specTokenKind first.kind = .leftParen
  · simp only [ite_eq_left hk]
    exact group_spec src mode ctx first.span.stop _ hm hp (Nat.lt_succ_self _)
  · simp only [ite_eq_right hk, starts_eq src mode ctx first false hm, WP.spec_ok]

theorem constraint_route_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) (hp : pos.val ≤ src.spec.bytes.length) :
    constraint_route src mode (full.project ctx) pos ⦃ r =>
      specLex (Option.map specToken) r = Full.constraintRoute src.spec ctx pos.val ⦄ := by
  unfold constraint_route Full.constraintRoute
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    apply WP.spec_bind (malformed_spec src mode pos e false hm hp hs.symm)
    intro test ht
    change test = (Initial.malformedToken src.spec.bytes
      (Initial.Doc.Reader.probe ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val) ctx.mode).any
        (· != .privateName) at ht
    simp only [specScan, ← ht]
    cases test <;> erw [WP.spec_ok] <;> rfl
  | Ok first =>
    have seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal =
        .ok (specToken first) := hs.symm
    apply WP.spec_bind (ahead_spec src mode ctx first hm (reader.scan_valid seen).1.1.bounds.2)
    intro test ht
    have expr := yield_expression.expression_start_eq src mode ctx first hm
    simp only [specScan, show (full.project ctx).allow_in = ctx.flags.allowIn by rfl,
      expr, Std.bind_ok, ← ht]
    cases test <;> cases Full.startsExpressionAt src.spec ctx (specToken first) <;>
      erw [WP.spec_ok] <;> rfl

end seedbed_typescript.parser.driver.type_ahead
