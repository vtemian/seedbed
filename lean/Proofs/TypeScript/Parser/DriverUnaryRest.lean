import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverJsxRoot
import Spec.TypeScript.Full.UnaryRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

private theorem fallback_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (jsx : Bool) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val) :
    retry q (.UnaryFallback jsx) ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.unaryFallback ctx q.pos.val jsx
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val))) next s ⦄ := by
  let inner := ctx.enter (.jsx .expression)
  let child := { q with context := full.project inner }
  have mode : inner.mode = specMode s.mode := hm
  have eq : retry q (.UnaryFallback jsx) = fallback q jsx := rfl
  rw [eq]
  cases jsx <;> simp only [fallback, hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok,
    jsx_choice.root, Full.unaryFallback]
  · exact Delivers.forward (owner := .unary_expression) (label := "update")
      (Children.node (q := child) ih .UpdateExpression rfl mode rfl h)
  · exact jsx_choice.root_spec src s child ctx false hm rfl h ih

theorem rest_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (item : Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (nodePost src s (Full.unaryRest ctx q.pos.val item
      (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)))
      (.Call (.Node .AwaitExpression) q (.Retry q (.UnaryAssertion (Full.unaryIsJsx ctx item)))) s := by
  rw [Full.unaryRest]
  refine Delivers.choice (ih.node .AwaitExpression rfl hm hc h) ?_
  intro t ext _
  have mode := hm.trans (congrArg specMode ext.1.symm)
  have jump (jsx : Bool) :
      retry q (.UnaryAssertion jsx) =
        ok (.Call (.Node .TypeAssertion) q (.Retry q (.UnaryFallback jsx))) := rfl
  rw [jump, WP.spec_ok]
  refine Delivers.choice (ih.node .TypeAssertion rfl mode hc ext.2.1) ?_
  intro u more _
  exact fallback_spec src u q ctx _ (mode.trans (congrArg specMode more.1.symm)) hc more.2.1 ih

end seedbed_typescript.parser.driver.unary
