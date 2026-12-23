import Proofs.TypeScript.Parser.DriverDeclarationWord
import Spec.TypeScript.Full.DeclarationListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declarations

open Spec.TypeScript

private theorem resources (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (nodePost src s (Full.resourceDeclarations ctx q.pos.val
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)))
      (.Call (.Node .UsingDeclaration) q (.Retry q .AwaitUsing)) s := by
  rw [Full.resourceDeclarations]
  apply Delivers.choice (ih.node (q := q) .UsingDeclaration rfl hm hc h)
  intro t ext _
  rw [retry, WP.spec_ok]
  exact Delivers.forward (ih.node (q := q) .AwaitUsingDeclaration rfl
    (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1)

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .declaration_list ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_declaration_list _ rfl, Full.declarationListReply, start]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwVar = .kwVar by rfl, show specTokenKind .KwLet = .kwLet by rfl,
      show specTokenKind .KwConst = .kwConst by rfl]
    split
    · apply WP.spec_mono (word_spec src s q ctx hm hc h h32 ih .Var .KwVar)
      rintro ⟨k, out⟩ result
      exact result.tagged _ _ _
    split
    · apply WP.spec_mono (word_spec src s q ctx hm hc h h32 ih .Let .KwLet)
      rintro ⟨k, out⟩ result
      exact result.tagged _ _ _
    split
    · apply WP.spec_mono (word_spec src s q ctx hm hc h h32 ih .Const .KwConst)
      rintro ⟨k, out⟩ result
      exact result.tagged _ _ _
    rw [WP.spec_ok]
    exact resources src s q ctx hm hc h ih

end seedbed_typescript.parser.driver.declarations
