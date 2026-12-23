import Proofs.TypeScript.Parser.DriverBinaryLevel
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

private theorem is_in (op : Full.BinaryOp) :
    decide (op.token = .kwIn) = (op == .kwIn) := by
  cases op <;> rfl

private theorem is_instanceof (op : Full.BinaryOp) :
    decide (op.token = .kwInstanceof) = (op == .kwInstanceof) := by
  cases op <;> rfl

theorem escaped_eq (l : Level) (x : token.Token) (op : Full.BinaryOp)
    (hk : specTokenKind x.kind = op.token) :
    escaped l x = ok (Full.operatorEscaped (rule.decode (.Node l.rule)) op (specToken x)) := by
  cases l
  case Relational =>
    change escaped .Relational x = ok (op.escaped (specToken x))
    simp only [escaped, kind_eq, hk, Std.bind_ok, ↓reduceIte, Full.BinaryOp.escaped,
      show specTokenKind .KwIn = .kwIn by rfl, show specTokenKind .KwInstanceof = .kwInstanceof by rfl,
      show (specToken x).flags.fixed = x.flags.fixed by rfl,
      show (specToken x).flags.braced = x.flags.braced by rfl, is_in, is_instanceof]
    cases (op == .kwIn) <;> cases (op == .kwInstanceof) <;> cases x.flags.fixed <;> rfl
  all_goals
    simp only [escaped, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem assertion_eq (k : token.TokenKind) :
    assertion k = ok (if specTokenKind k = .kwAs ∨ specTokenKind k = .kwSatisfies then true else false) := by
  simp only [assertion, kind_eq, Std.bind_ok,
    show specTokenKind .KwAs = .kwAs by rfl, show specTokenKind .KwSatisfies = .kwSatisfies by rfl]
  by_cases a : specTokenKind k = .kwAs <;> by_cases b : specTokenKind k = .kwSatisfies <;>
    simp [a, b]

private def assertionStep (head : Head) (left : full.Parsed) (x : token.Token) : Step :=
  if (specToken x).kind = .kwAs ∨ (specToken x).kind = .kwSatisfies then
    if (specToken x).precedingLineBreak then .Done (.Ok (.Node left))
    else if (specToken x).flags.fixed || (specToken x).flags.braced then
      .Done (.Err (.Parse (.SyntaxError x.span.start)))
    else .Call (.Node .«Type») ⟨x.span.stop, head.depth, head.context⟩ (.Initializer head.saved)
  else .Done (.Ok (.Node left))

private theorem fallback_eq (head : Head) (left : full.Parsed) (x : token.Token) :
    fallback head left x =
      ok (if rule.decode (.Node head.level.rule) = .relational then assertionStep head left x
        else .Done (.Ok (.Node left))) := by
  obtain ⟨l, saved, depth, ctx⟩ := head
  cases l
  case Relational =>
    simp only [fallback, assertion_eq, assertionStep, yield_expression.preceding_line_break_eq,
      Std.bind_ok, ↓reduceIte, show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).flags.fixed = x.flags.fixed by rfl,
      show (specToken x).flags.braced = x.flags.braced by rfl]
    by_cases key : specTokenKind x.kind = .kwAs ∨ specTokenKind x.kind = .kwSatisfies
    · simp only [ite_eq_left key]
      cases (specToken x).precedingLineBreak <;> cases x.flags.fixed <;> cases x.flags.braced <;> rfl
    · simp only [ite_eq_right key]
      rfl
  all_goals
    simp only [fallback, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem request_type (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (depth : Nat) (h : s.log.Valid) (ih : Children src depth)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (hd : q.depth.val = depth) (ext : full.Extends s t) :
    Delivers src (depth + 1) (nodePost src s
      (.fail (if depth = 0 then .exhausted else .pending .type)))
      (.Call (.Node .«Type») q (.Initializer s.log.live)) t := by
  apply Delivers.call (Nat.lt_succ_of_le hd.le)
    (ih t q (.Node .«Type») ctx hd hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .type ctx q.pos.val) at post
  have off : Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .type ctx q.pos.val = .fail (if depth = 0 then .exhausted else .pending .type) := by
    rw [Initial.run, Full.incremental_pending rfl rfl, hd]
    cases depth <;> rfl
  rw [off] at post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  unfold resume
  cases r with
  | Ok =>
    obtain ⟨_, _, _, hit, _⟩ := result
    contradiction
  | Err err =>
    cases err with
    | Pending target =>
      simp
      step with trace.Trace.rollback h grow.2.1 grow.2.2.2 as ⟨log, valid, _, tokens⟩
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, result.2⟩
    | Parse e =>
      simp
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case Miss =>
        have impossible := result.2
        cases depth <;> simp at impossible
      all_goals exact result

theorem fallback_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : full.Parsed) (a : Full.Node) (first : Initial.Derivation)
    (x : token.Token) (depth : Nat) (h : s.log.Valid) (ih : Children src depth)
    (hm : ctx.mode = specMode t.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t left a left.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    (do let step ← fallback head left x; ok (step, t)) ⦃ next u =>
      Delivers src (depth + 1) (nodePost src s (Initial.prependReply first
        (match Full.operatorIssue (rule.decode (.Node head.level.rule)) depth (specToken x) with
         | none => .hit a left.span.stop.val {}
         | some why => .fail why))) next u ⦄ := by
  have close : Delivers src (depth + 1) (nodePost src s
      (Initial.prependReply first (.hit a left.span.stop.val {}))) (.Done (.Ok (.Node left))) t := by
    apply Delivers.done
    refine ⟨ext, a, left.span.stop.val, first.append {}, rfl, ⟨left, rfl, rel⟩, ?_⟩
    simp [Initial.Derivation.append, ht]
  rw [fallback_eq, Std.bind_ok, WP.spec_ok, Full.operatorIssue]
  by_cases owner : rule.decode (.Node head.level.rule) = .relational
  case neg =>
    simp only [ite_eq_right owner]
    exact close
  simp only [ite_eq_left owner, Full.relationalIssue, assertionStep]
  by_cases key : (specToken x).kind = .kwAs ∨ (specToken x).kind = .kwSatisfies
  case neg =>
    simp only [ite_eq_right key]
    exact close
  simp only [ite_eq_left key]
  cases (specToken x).precedingLineBreak
  case true => exact close
  cases ((specToken x).flags.fixed || (specToken x).flags.braced)
  case true =>
    apply Delivers.done
    exact ⟨ext, rfl⟩
  let child : full.Request := ⟨x.span.stop, head.depth, head.context⟩
  rw [saved]
  exact request_type src s t child ctx depth h ih hm hc hd ext

end seedbed_typescript.parser.driver.binary
