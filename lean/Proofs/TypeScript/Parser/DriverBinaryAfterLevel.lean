import Proofs.TypeScript.Parser.DriverBinaryLevel
import Proofs.TypeScript.Parser.DriverBinaryPublish
import Proofs.TypeScript.Parser.DriverMissing
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

def OuterTail (src : Slice U8) (s : full.Parser) (head : Head) (ctx : Initial.Context)
    (start depth fuel : Nat) : Prop :=
  ∀ (t : full.Parser) (left : cursor.Read) (a : Full.Node) (first : Initial.Derivation),
    full.Extends s t →
    left.Valid (specSource src) start t a left.stop.val →
    t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens →
    (specSource src).length - left.stop.val < fuel →
    tail src t head left ⦃ next u => Delivers src (depth + 1) (cursorPost src start s
      (Initial.prependReply first (Full.operatorRest (specSource src) ctx depth (head.level.ops ctx)
        (nodeRun (specSource src) depth head.level.operand ctx) a left.stop.val fuel))) next u ⦄

def afterRule : Full.AfterLevel → rule.NodeRule
  | .powers => .ExponentiationExpression
  | .sums => .Multiplicative
  | .shifts => .Additive

theorem after_operand_eq (k : token.TokenKind) :
    after_operand k = ok ((Full.afterTypeSelect (specTokenKind k)).map (fun p => afterRule p.1)) := by
  simp only [after_operand, kind_eq, Std.bind_ok, decide_eq_true_eq]
  generalize specTokenKind k = x
  cases x <;> rfl

theorem post_after (level : Full.AfterLevel) {src : Source} {d pos : Nat}
    {ctx : Initial.Context} {s t : full.Parser} {v : Reply} :
    dispatch.StagePost (EntryRel src pos (rule.decode (.Node (afterRule level)))) s v t
      (Initial.run (Full.incremental Full.driverRules) src d
        (rule.decode (.Node (afterRule level))) ctx pos) →
    dispatch.StagePost (dispatch.CursorValue src pos) s v t
      (level.child (Initial.run (Full.incremental Full.driverRules) src d) ctx pos) := by
  intro result
  cases level <;> first | exact result | exact dispatch.StagePost.cursor result pos

end seedbed_typescript.parser.driver.binary
