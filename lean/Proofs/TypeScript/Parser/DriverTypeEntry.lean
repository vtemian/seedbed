import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.ConditionalTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

theorem entry_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let next ← entry src q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type ctx q.pos.val)) next t ⦄ := by
  let c := ctx.enter .type
  let target := { q with context := { q.context with yield_context := false, await_context := false } }
  have mode : c.mode = specMode s.mode := hm
  have context : target.context = full.project c := by simp only [target, hc]; rfl
  rw [Full.run_incremental_type _ rfl, reader.Input.typed_eq]
  cases js : src.javascript
  case some =>
    simp only [entry, js, core.option.Option.is_some, Option.isSome, ↓reduceIte,
      failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  rw [ite_eq_left (by rfl)]
  simp only [entry, js, core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
    ↓reduceIte, Std.bind_ok, WP.spec_ok]
  refine Delivers.choice (ih s target (.Node .FunctionType) c rfl mode context h) ?_
  intro t ext _
  have mt := mode.trans (congrArg specMode ext.1.symm)
  simp only [retry, WP.spec_ok]
  refine Delivers.choice (ih t target (.Node .ConstructorType) c rfl mt context ext.2.1) ?_
  intro u more _
  have mu := mt.trans (congrArg specMode more.1.symm)
  simp only [retry, WP.spec_ok]
  exact Delivers.forward (ih u target (.Node .ConditionalType) c rfl mu context more.2.1)

end seedbed_typescript.parser.driver.conditional_type
