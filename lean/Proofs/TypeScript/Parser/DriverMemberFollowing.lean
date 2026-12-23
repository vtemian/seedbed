import Proofs.TypeScript.Parser.DriverMemberAppend
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member

open Spec.TypeScript

def Following.check : Following → Except Initial.Failure Unit
  | .Absent => .error .miss
  | .Property => .ok ()
  | .Exhausted => .error .exhausted

private theorem property_ahead_spec (src : Slice U8) (mode : token.Mode)
    (depth pos : Usize) (ctx : Initial.Context) (question : Bool)
    (hm : ctx.mode = specMode mode) :
    property_ahead src mode depth pos question ⦃ r => r.check =
      Full.instantiationName question (Initial.run (Full.incremental Full.driverRules)
        (specSource src) depth.val .property_access ctx pos.val) ⦄ := by
  rw [Full.instantiationName_run]
  unfold property_ahead
  split
  next =>
    rw [WP.spec_ok, show depth.val = 0 by scalar_tac]
    rfl
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.run_property_access, Full.propertyAccessReply, hm]
    apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
    intro item hi
    simp only [specGoal] at hi
    rw [← hi]
    cases item with
    | Err => rw [WP.spec_ok]; rfl
    | Ok x =>
      by_cases shallow : depth = 1#usize
      · simp only [specScan, ite_eq_left shallow, ite_eq_left (show d = 0 by scalar_tac),
          WP.spec_ok]
        rfl
      simp only [specScan, ite_eq_right shallow, ite_eq_right (show d ≠ 0 by scalar_tac),
        named.property_word_eq, Std.bind_ok]
      cases Full.propertyWord (specToken x) with
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Full.propertyLook,
          yield_expression.preceding_line_break_eq, Std.bind_ok]
        cases (specToken x).precedingLineBreak with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Full.instantiationName_hit, kind_eq,
            Std.bind_ok, show (specToken x).kind = specTokenKind x.kind by rfl,
            show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl]
          cases question <;> by_cases hp : specTokenKind x.kind = .privateIdentifier <;>
            simp [hp, Following.check]
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (scanner.scan_correct src x.span.stop .Normal mode)
          intro peek hn
          simp only [specGoal] at hn
          rw [hm, show (specToken x).span.stop = x.span.stop.val by rfl, ← hn]
          cases peek with
          | Err => rw [WP.spec_ok]; rfl
          | Ok y =>
            simp only [specScan, yield_expression.preceding_line_break_eq, named.property_word_eq,
              Std.bind_ok, kind_eq, show (specToken x).kind = specTokenKind x.kind by rfl,
              show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl]
            cases (specToken y).precedingLineBreak <;> cases Full.propertyWord (specToken y) <;>
              cases question <;> by_cases hp : specTokenKind x.kind = .privateIdentifier <;>
              simp [hp, Following.check, Full.instantiationName_hit, Full.instantiationName,
                Full.propertyHit, show (specToken x).kind = specTokenKind x.kind by rfl,
                Full.Node.inContext, Full.Node.kind, Initial.Failure.speculate]

theorem Path.following_spec (p : Path) (mode : token.Mode) (pos : Usize)
    (hm : p.ctx.mode = specMode mode) :
    following p.src mode p.head.inner.depth p.head.owner pos ⦃ r => r.check =
      Full.instantiationCheck p.source p.ctx p.read p.site.optional pos.val ⦄ := by
  unfold following Full.instantiationCheck
  apply WP.spec_bind (scanner.scan_correct p.src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Dot = .dot by rfl,
      show specTokenKind .QuestionDot = .questionDot by rfl]
    by_cases dot : specTokenKind x.kind = .dot
    · simp only [ite_eq_left dot]
      exact property_ahead_spec p.src mode p.head.inner.depth x.span.stop p.ctx false hm
    simp only [ite_eq_right dot]
    cases owner : p.head.owner with
    | Member =>
      simp only [Path.site, owner, Owner.site, Full.AccessSite.optional, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rfl
    | Left =>
      by_cases optional : specTokenKind x.kind = .questionDot
      · simp [Path.site, owner, Owner.site, Full.AccessSite.optional, optional]
        exact property_ahead_spec p.src mode p.head.inner.depth x.span.stop p.ctx true hm
      · simp [Path.site, owner, Owner.site, Full.AccessSite.optional, optional, Following.check]

end seedbed_typescript.parser.driver.member
