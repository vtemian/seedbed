import Proofs.Parser.SimpleStmtExpr
import Proofs.Parser.YieldExpr
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def yieldStmtBody : RuleFn := fun src state pos val => do
  let (r1, state1) ← parser.expression.parse_yield_expr src state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => do
      let r2 ← parser.no_match tree.NodeId
      ok (r2, state1)
    | some value =>
      parser.action.finish state1 (tree.NodeKind.Stmt (tree.Stmt.Expr value.value)) pos value.«end»
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (parser.Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_yield_stmt_eq : statement.parse_yield_stmt = viaDescend yieldStmtBody := by
  funext src s pos x
  unfold statement.parse_yield_stmt viaDescend yieldStmtBody
  rfl

theorem yield_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .yield_stmt =
    .choice ([] ++ [passAlt .yield_expr]) := rfl

theorem yield_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .yield_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem yield_stmt_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .yield_stmt p q (.alt 0 (.seq [.val (.node v)])) =
      .node (.expr v (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.yieldStmtAction]

theorem yield_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .yield_expr seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .yield_expr expression.parse_yield_expr y) :
    AltSpec st toks src seeds pos yieldStmtBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .yield_expr)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .yield_stmt pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold yieldStmtBody
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .yield_expr)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .yield_expr).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .yield_expr)
  have hA0 := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ∃ v, t = .seq [.val (.node v)] ∧ Means (viewOf s1) hit.value v)
    (agree_of_agrees (agrees_fuel_le st _ _ .yield_expr _ _ hf _ g6)
      (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv], hmv⟩)
  rw [← hF] at hA0
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, trivial, agree_err_q hA0⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA0⟩
    | some value =>
      simp only []
      obtain ⟨t, hev, v, htv, hmv⟩ := hA0
      subst htv
      obtain ⟨g31, g32, g33⟩ := g3
      step with finish_extra toks s1 (.Stmt (.Expr value.value)) pos value.«end» g1 hr hp g32
        (fun _ => g4.2) as ⟨r4, s4, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, range, hn, hsp⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
      · have hsub : (viewOf s1).Sub (viewOf s4) := f2.2
        refine ⟨f1, g2.trans f2, ⟨g31, g32, by rw [viewOf_nodes hn]; simp [hid]⟩, g4,
          ⟨by rw [f3]; exact MemoCorrect.grow g5 hsub, by rw [f3]; exact g7⟩,
          .seq [.val (.node v)], hev, ⟨.expr v (Spec.extra (specToks toks) pos.val value.«end».val),
            yield_stmt_actions st _ pos.val _ v, ?_⟩⟩
        rw [← hsp, hn]
        exact expr_means (viewOf s1) id value.value range v hid hmv

theorem yield_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hY : RuleSpec st toks src .yield_expr expression.parse_yield_expr x) :
    RawSpec st toks src .yield_stmt yieldStmtBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .yield_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (yield_alt st toks src seeds pos x _ (by scalar_tac) (SeedsFit.lower hfit (by decide)) he hr hp hY))
  rw [chain_run st _ _ .yield_stmt pos.val [] (passAlt .yield_expr)
    (yield_stmt_not_leftRec st) (yield_stmt_body st) n]
  rfl

theorem parse_yield_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hY : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .yield_expr expression.parse_yield_expr c) :
    RuleSpec st toks src .yield_stmt statement.parse_yield_stmt b := by
  rw [parse_yield_stmt_eq]
  exact desc_rule_step st toks src .yield_stmt yieldStmtBody b
    (fun c hc => yield_raw_step st toks src hr c (hY c hc))

end seedbed_python.parser
