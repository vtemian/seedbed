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

theorem star_expressions_body : Spec.pythonGrammar.body .star_expressions =
    .choice ([starTupleAlt, starSingleAlt] ++ [passAlt .star_expression]) := rfl

theorem star_expressions_not_leftRec :
    Spec.pythonGrammar.leftRec .star_expressions = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem star_expressions_actions (toks : List Spec.Tok) (p : Nat) :
    (∀ q a items o, Spec.pythonGrammar.action src toks .star_expressions p q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Load (Spec.extra toks p q))) ∧
    (∀ q a j, Spec.pythonGrammar.action src toks .star_expressions p q
      (.alt 1 (.seq [.val (.node a), .tok j])) = .node (.tuple [a] .Load (Spec.extra toks p q))) ∧
    (∀ q v, Spec.pythonGrammar.action src toks .star_expressions p q (.alt 2 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun q a items o => ?_, fun q a j => ?_, fun q v => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.spineAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.spineAction, Spec.starExpressionsAction,
      Spec.passOn]

theorem star_expressions_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .star_expression expression.parse_star_expression x) :
    RawSpec toks src .star_expressions starExpressionsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starExpressionsBody
  refine raw_of_alt toks src seeds .star_expressions _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x tupleFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val starTupleAlt)
      (star_tuple_alt toks src seeds pos x _ (fun q a items o => (star_expressions_actions _ pos.val).1 q a items o)
        (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)
      (orElse_spec toks src seeds pos x singleFn _ _ _ ((x.val + 1) / 2 - 1) 1 _
        (cx_mono (specSrc src) (specToks toks) pos.val starSingleAlt)
        (star_single_alt toks src seeds pos x _ (fun q a j => (star_expressions_actions _ pos.val).2.1 q a j)
          (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hS)
        (last_spec toks src seeds pos x _ _ _ 2 _ (pass_alt toks src seeds .star_expressions
          .star_expression 2 _ pos x _ (fun q v => (star_expressions_actions _ pos.val).2.2 q v)
          (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS))))
  rw [chain_run _ _ .star_expressions pos.val [starTupleAlt, starSingleAlt] (passAlt .star_expression)
    (star_expressions_not_leftRec) (star_expressions_body) n]
  rfl

theorem parse_star_expressions_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .star_expression expression.parse_star_expression c) :
    RuleSpec toks src .star_expressions expression.parse_star_expressions b := by
  rw [parse_star_expressions_eq]
  exact desc_rule_step toks src .star_expressions starExpressionsBody b
    (fun c hc => star_expressions_raw_step toks src hr c (hS c hc))

end seedbed_python.parser
