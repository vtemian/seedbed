import Proofs.Parser.StarTuple
import Proofs.Parser.StarSingle
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def annotatedRhsBody : RuleFn :=
  orElse expression.parse_yield_expr expression.parse_star_expressions

theorem parse_annotated_rhs_eq : statement.parse_annotated_rhs = viaDescend annotatedRhsBody := by
  funext src s pos x
  unfold statement.parse_annotated_rhs viaDescend annotatedRhsBody orElse
  rfl

theorem annotated_rhs_body (st : Spec.Stubs) : (Spec.grammar st).body .annotated_rhs =
    .choice ([passAlt .yield_expr] ++ [passAlt .star_expressions]) := rfl

theorem annotated_rhs_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .annotated_rhs = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem annotated_rhs_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q i : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .annotated_rhs p q (.alt i (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.annotatedRhsAction, Spec.passOn]

theorem annotated_rhs_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hY : RuleSpec st toks src .yield_expr expression.parse_yield_expr x)
    (hS : RuleSpec st toks src .star_expressions expression.parse_star_expressions x) :
    RawSpec st toks src .annotated_rhs annotatedRhsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold annotatedRhsBody
  refine raw_of_alt st toks src seeds .annotated_rhs _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x expression.parse_yield_expr _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .yield_expr))
      (pass_alt st toks src seeds .annotated_rhs .yield_expr 0 _ pos x _
        (fun q v => annotated_rhs_actions st _ pos.val q 0 v)
        (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hY)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .annotated_rhs .star_expressions 1 _ pos x _
        (fun q v => annotated_rhs_actions st _ pos.val q 1 v)
        (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hS)))
  rw [chain_run st _ _ .annotated_rhs pos.val [passAlt .yield_expr] (passAlt .star_expressions)
    (annotated_rhs_not_leftRec st) (annotated_rhs_body st) n]
  rfl

theorem parse_annotated_rhs_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hY : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .yield_expr expression.parse_yield_expr c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_expressions expression.parse_star_expressions c) :
    RuleSpec st toks src .annotated_rhs statement.parse_annotated_rhs b := by
  rw [parse_annotated_rhs_eq]
  exact desc_rule_step st toks src .annotated_rhs annotatedRhsBody b
    (fun c hc => annotated_rhs_raw_step st toks src c (hY c hc) (hS c hc))

end seedbed_python.parser
