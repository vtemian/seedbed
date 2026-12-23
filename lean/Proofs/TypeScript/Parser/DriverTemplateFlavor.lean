import Proofs.TypeScript.Parser.DriverNodeRun
import Spec.TypeScript.Full.TemplateRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.template

open Spec.TypeScript

def Flavor.rule : Flavor → rule.NodeRule
  | .Ordinary => .TemplateExpression
  | .Tagged => .TaggedTemplate
  | .«Type» => .TemplateLiteralType

def Flavor.spanRule : Flavor → rule.NodeRule
  | .Ordinary => .TemplateSpan
  | .Tagged => .TaggedTemplateSpan
  | .«Type» => .TemplateTypeSpan

def Flavor.childRule : Flavor → rule.NodeRule
  | .Ordinary | .Tagged => .Expression
  | .«Type» => .«Type»

def Flavor.childContext (f : Flavor) (ctx : Initial.Context) : Initial.Context :=
  match f with
  | .Ordinary | .Tagged => ctx.enter .allowIn
  | .«Type» => ctx

def Flavor.target : Flavor → Full.TemplateTarget
  | .Ordinary | .Tagged => .expression
  | .«Type» => .type

def Flavor.goal : Flavor → token.Goal
  | .Ordinary | .«Type» => .TemplateStart
  | .Tagged => .Normal

def Flavor.continuationGoal : Flavor → token.Goal
  | .Ordinary | .«Type» => .TemplateContinuation
  | .Tagged => .TaggedTemplateContinuation

theorem child_mode (f : Flavor) (ctx : Initial.Context) :
    (f.childContext ctx).mode = ctx.mode := by
  cases f <;> rfl

theorem span_rule_eq (f : Flavor) : span_rule f = ok f.spanRule := by
  cases f <;> rfl

theorem next_span_eq (f : Flavor) (head : full.NodeId) (spans : list.Head) :
    next_span f head spans = ok (.Call (.Node f.spanRule)
      ⟨spans.items.span.stop, spans.depth, spans.context⟩ (.TemplateSpans f head spans)) := by
  rw [next_span, span_rule_eq, Std.bind_ok]

theorem span_eq (f : Flavor) (inner : full.Request) (ctx : Initial.Context)
    (hc : inner.context = full.project ctx) :
    span inner f = ok (.Call (.Node f.childRule) {inner with context := full.project (f.childContext ctx)}
      (.TemplateChild f inner.context)) := by
  obtain ⟨pos, depth, context⟩ := inner
  change context = full.project ctx at hc
  subst context
  cases f <;> simp only [span, Std.bind_ok] <;> rfl

variable {src : Source} {d pos : Nat} {ctx : Initial.Context} {s t : full.Parser} {v : Reply}

theorem post_child (f : Flavor) :
    dispatch.StagePost (EntryRel src pos (rule.decode (.Node f.childRule))) s v t
      (Initial.run (Full.incremental Full.driverRules) src d (rule.decode (.Node f.childRule)) ctx pos) ↔
    dispatch.StagePost (NodeValue src) s v t (nodeRun src d f.childRule ctx pos) :=
  post_node f.childRule (by cases f <;> rfl)

theorem post_span (f : Flavor) :
    dispatch.StagePost (EntryRel src pos (rule.decode (.Node f.spanRule))) s v t
      (Initial.run (Full.incremental Full.driverRules) src d (rule.decode (.Node f.spanRule)) ctx pos) ↔
    dispatch.StagePost (NodeValue src) s v t (nodeRun src d f.spanRule ctx pos) :=
  post_node f.spanRule (by cases f <;> rfl)

theorem post_template (f : Flavor) :
    dispatch.StagePost (EntryRel src pos (rule.decode (.Node f.rule))) s v t
      (Initial.run (Full.incremental Full.driverRules) src d (rule.decode (.Node f.rule)) ctx pos) ↔
    dispatch.StagePost (NodeValue src) s v t (nodeRun src d f.rule ctx pos) :=
  post_node f.rule (by cases f <;> rfl)

theorem spanProgress (f : Flavor) : Full.ArrayProgress src (nodeRun src d f.spanRule ctx) := by
  cases f with
  | Ordinary => exact Full.templateSpanProgress (extra := Full.driverRules) (d := d) (ctx := ctx)
  | Tagged => exact Full.taggedTemplateSpanProgress (extra := Full.driverRules) (d := d) (ctx := ctx)
  | «Type» => exact Full.templateTypeSpanProgress (extra := Full.driverRules) (d := d) (ctx := ctx)

theorem run_template (f : Flavor) (d : Nat) (on : Full.driverRules (rule.decode (.Node f.rule)) = true) :
    nodeRun src (d + 1) f.rule ctx pos =
      Full.templateReply src ctx pos (rule.decode (.Node f.rule)) f.target (specGoal f.goal)
        (nodeRun src d f.spanRule ctx) := by
  cases f with
  | Ordinary => exact Full.run_incremental_template_expression (ctx := ctx) d on
  | Tagged => exact Full.run_incremental_tagged_template (ctx := ctx) d on
  | «Type» => exact Full.run_incremental_template_literal_type (ctx := ctx) d on

theorem run_span (f : Flavor) (d : Nat) (on : Full.driverRules (rule.decode (.Node f.spanRule)) = true) :
    nodeRun src (d + 1) f.spanRule ctx pos =
      Full.templateSpanReply src ctx pos (rule.decode (.Node f.spanRule)) f.target
        (specGoal f.continuationGoal) (nodeRun src d f.childRule (f.childContext ctx) pos) := by
  cases f with
  | Ordinary => exact Full.run_incremental_template_span (ctx := ctx) d on
  | Tagged => exact Full.run_incremental_tagged_template_span (ctx := ctx) d on
  | «Type» => exact Full.run_incremental_template_type_span (ctx := ctx) d on

end seedbed_typescript.parser.driver.template
