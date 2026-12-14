import Proofs.Parser.StarTuple
import Proofs.Parser.StarSingle
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starExpressionsBody : RuleFn :=
  orElse tupleFn (orElse singleFn expression.parse_star_expression)

theorem parse_star_expressions_eq : expression.parse_star_expressions = viaDescend starExpressionsBody := by
  funext src s pos x
  unfold expression.parse_star_expressions viaDescend starExpressionsBody orElse tupleFn singleFn
  rfl

theorem star_expressions_body (st : Spec.Stubs) : (Spec.grammar st).body .star_expressions =
    .choice ([starTupleAlt, starSingleAlt] ++ [passAlt .star_expression]) := rfl

theorem star_expressions_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .star_expressions = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_expressions_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p : Nat) :
    (∀ q a items o, (Spec.grammar st).action src toks .star_expressions p q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Load (Spec.extra toks p q))) ∧
    (∀ q a j, (Spec.grammar st).action src toks .star_expressions p q
      (.alt 1 (.seq [.val (.node a), .tok j])) = .node (.tuple [a] .Load (Spec.extra toks p q))) ∧
    (∀ q v, (Spec.grammar st).action src toks .star_expressions p q (.alt 2 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun q a items o => ?_, fun q a j => ?_, fun q v => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starExpressionsAction,
      Spec.passOn]

theorem star_expressions_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_expression expression.parse_star_expression x) :
    RawSpec st toks src .star_expressions starExpressionsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starExpressionsBody
  refine raw_of_alt st toks src seeds .star_expressions _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x tupleFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val starTupleAlt)
      (star_tuple_alt st toks src seeds pos x _ (fun q a items o => (star_expressions_actions st _ pos.val).1 q a items o)
        (SeedsFit.lower hfit (by simp [rank])) he hr hp (by scalar_tac) hS)
      (orElse_spec st toks src seeds pos x singleFn _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val starSingleAlt)
        (star_single_alt st toks src seeds pos x _ (fun q a j => (star_expressions_actions st _ pos.val).2.1 q a j)
          (SeedsFit.lower hfit (by simp [rank])) he hr hp (by scalar_tac) hS)
        (last_spec st toks src seeds pos x _ _ _ 2 _ (pass_alt st toks src seeds .star_expressions
          .star_expression 2 _ pos x _ (fun q v => (star_expressions_actions st _ pos.val).2.2 q v)
          (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hS))))
  rw [chain_run st _ _ .star_expressions pos.val [starTupleAlt, starSingleAlt] (passAlt .star_expression)
    (star_expressions_not_leftRec st) (star_expressions_body st) n]
  rfl

theorem parse_star_expressions_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_expression expression.parse_star_expression c) :
    RuleSpec st toks src .star_expressions expression.parse_star_expressions b := by
  rw [parse_star_expressions_eq]
  exact desc_rule_step st toks src .star_expressions starExpressionsBody b
    (fun c hc => star_expressions_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
