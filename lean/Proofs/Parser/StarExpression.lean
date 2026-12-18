import Proofs.Parser.CachedArgument
import Proofs.Parser.Prefix
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem starred_means (l : View) (id operand : tree.NodeId) (range : text.TextRange) (v : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l operand v) :
    Means (l.push ⟨.Expr (.Starred operand .Load), range⟩) id (.starred v .Load (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Expr (.Starred operand .Load), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k operand = some v from
    meaning_le (View.Sub.push l _) k operand v hk]
  rfl

def starAlt : RuleFn :=
  prefixFn .Star (fun v => .Expr (.Starred v .Load)) expression.parse_bitwise_or

def starExpressionBody : RuleFn := fun src s pos x => do
  if x > 32#usize then
    let star ← parser.«at» s pos .Star
    if star then memoBody .StarExpression src s pos x
    else expression.parse_expression src s pos x
  else memoBody .StarExpression src s pos x

theorem parse_star_expression_eq :
    expression.parse_star_expression = viaDescend starExpressionBody := by
  funext src s pos x
  unfold expression.parse_star_expression viaDescend starExpressionBody memoBody
  rfl

theorem starred_eq : expression.starred = starAlt := by
  funext src s pos x
  unfold expression.starred starAlt prefixFn
  rfl

theorem star_expression_raw_eq :
    expression.star_expression_raw = orElse starAlt expression.parse_expression := by
  funext src s pos x
  unfold expression.star_expression_raw orElse
  rw [starred_eq]
  rfl

theorem star_expression_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .StarExpression = expression.star_expression_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem star_expression_body :
    Spec.pythonGrammar.body .star_expression =
      .choice ([preAlt .Star .bitwise_or] ++ [passAlt .expression]) := rfl

theorem star_expression_not_leftRec :
    Spec.pythonGrammar.leftRec .star_expression = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem star_expression_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hB : RuleSpec toks src .bitwise_or expression.parse_bitwise_or x)
    (hE : RuleSpec toks src .expression expression.parse_expression x) :
    RawSpec toks src .star_expression expression.star_expression_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [star_expression_raw_eq]
  refine raw_of_alt toks src seeds .star_expression _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x starAlt _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (preAlt .Star .bitwise_or))
      (prefix_alt toks src seeds .star_expression .bitwise_or 0 expression.parse_bitwise_or .Star _ _ pos x _
        (Or.inl rfl)
        (fun l id operand range v hid hv => starred_means l id operand range v hid hv)
        (fun q v => by simp [grammar_action, Spec.spineAction,
          Spec.starExpressionAction])
        hfit he hr hp (by scalar_tac) hB)
      (last_spec toks src seeds pos x _ _ _ 1 _ (pass_alt toks src seeds
        .star_expression .expression 1 _ pos x _
        (fun q v => by simp [grammar_action, Spec.spineAction,
          Spec.starExpressionAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hE)))
  rw [chain_run _ _ .star_expression pos.val [preAlt .Star .bitwise_or] (passAlt .expression)
    (star_expression_not_leftRec) (star_expression_body) n]
  rfl

theorem parse_star_expression_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec toks src .bitwise_or expression.parse_bitwise_or c)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c) :
    RuleSpec toks src .star_expression expression.parse_star_expression b := by
  rw [parse_star_expression_eq]
  refine desc_rule_step toks src .star_expression starExpressionBody b ?_
  intro c hc
  have raw := star_expression_raw_step toks src hr c (hB c hc) (hE c hc)
  have memo := memoized_spec toks src .StarExpression expression.star_expression_raw
    star_expression_dispatch_eq c raw
  intro seeds s pos he hfit hg hp hml hm hms
  have cached := memo seeds s pos he hfit hg hp hml hm hms
  unfold starExpressionBody
  split
  · obtain ⟨star, hs, _⟩ := result_witness (at_spec toks s pos .Star hg)
    rw [hs, bind_ok]
    cases star
    · have eq : expression.star_expression_raw src s pos c = expression.parse_expression src s pos c := by
        unfold expression.star_expression_raw expression.starred
        simp [hs, no_match, core.result.Result.Insts.CoreOpsTry.branch]
      rw [← eq]
      exact raw seeds s pos he hfit hg hp hml hm hms
    · exact cached
  · exact cached

end seedbed_python.parser
