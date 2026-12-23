import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.Full.SelectionRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem select_ref {src : Slice U8} {s : full.Parser} {q : full.Request}
    {ctx : Initial.Context} {owner : Rule} {label : String} {k : rule.Rule} {next : Next}
    {tail : Initial.Reply (Full.Value (rule.decode k))}
    (ih : Children src q.depth.val) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid)
    (rest : ∀ t : full.Parser, ctx.mode = specMode t.mode → t.log.Valid →
      retry q next ⦃ step => Delivers src (q.depth.val + 1) (valuePost src t tail) step t ⦄) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.choiceReply (Initial.markReply owner label q.pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          (rule.decode k) ctx q.pos.val)) tail)) (.Call k q (.Retry q next)) s := by
  apply Delivers.choice (ih.value s q k ctx rfl hm hc h)
  intro t ext _
  exact rest t (hm.trans (congrArg specMode ext.1.symm)) ext.2.1

theorem binding_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .binding_name ctx q.pos.val)) (.Call (.Node .BindingIdentifier) q (.Retry q .BindingArray)) s := by
  rw [Full.run_incremental_binding_name (extra := Full.driverRules) q.depth.val rfl]
  iterate 2
    refine select_ref ih hm hc h ?_
    intro s hm h
    simp only [retry, WP.spec_ok]
  exact Delivers.forward (ih.value s q (.Node .ObjectBindingPattern) ctx rfl hm hc h)

theorem statement_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .statement ctx q.pos.val)) (.Call (.Node .EmptyStatement) q (.Retry q .StatementBlock)) s := by
  rw [Full.run_incremental_statement (extra := Full.driverRules) q.depth.val rfl]
  iterate 15
    refine select_ref ih hm hc h ?_
    intro s hm h
    simp only [retry, WP.spec_ok]
  exact Delivers.forward (ih.value s q (.Node .ExpressionStatement) ctx rfl hm hc h)

theorem function_body_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .function_body ctx q.pos.val)) (.Call (.Node .Block) q .Forward) s := by
  rw [Full.run_incremental_function_body (extra := Full.driverRules) q.depth.val rfl]
  exact Delivers.forward (ih.value s q (.Node .Block) ctx rfl hm hc h)

theorem auto_accessor_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .auto_accessor ctx q.pos.val)) (.Call (.Node .PropertyDeclaration) q .Forward) s := by
  rw [Full.run_incremental_auto_accessor (extra := Full.driverRules) q.depth.val rfl]
  exact Delivers.forward (ih.value s q (.Node .PropertyDeclaration) ctx rfl hm hc h)

theorem iteration_statement_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .iteration_statement ctx q.pos.val)) (.Call (.Node .WhileStatement) q (.Retry q .IterationDo)) s := by
  rw [Full.run_incremental_iteration_statement (extra := Full.driverRules) q.depth.val rfl]
  iterate 2
    refine select_ref ih hm hc h ?_
    intro s hm h
    simp only [retry, WP.spec_ok]
  exact Delivers.forward (ih.value s q (.Node .ForStatement) ctx rfl hm hc h)

theorem module_declaration_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .module_declaration ctx q.pos.val)) (.Call (.Node .NamespaceBody) q (.Retry q .ModuleAmbient)) s := by
  rw [Full.run_incremental_module_declaration (extra := Full.driverRules) q.depth.val rfl]
  iterate 2
    refine select_ref ih hm hc h ?_
    intro s hm h
    simp only [retry, WP.spec_ok]
  exact Delivers.forward (ih.value s q (.Node .GlobalAugmentation) ctx rfl hm hc h)

theorem tuple_element_type_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .tuple_element_type ctx q.pos.val)) (.Call (.Node .RestType) q (.Retry q .TupleElement)) s := by
  rw [Full.run_incremental_tuple_element_type (extra := Full.driverRules) q.depth.val rfl]
  iterate 1
    refine select_ref ih hm hc h ?_
    intro s hm h
    simp only [retry, WP.spec_ok]
  exact Delivers.forward (ih.value s q (.Node .OptionalType) ctx rfl hm hc h)

end seedbed_typescript.parser.driver
