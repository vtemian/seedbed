import Proofs.TypeScript.Parser.DriverLoop
import Spec.TypeScript.Full.ArrayEntryRun
import Spec.TypeScript.RunHitLe
import Spec.TypeScript.JSDocHintSegment
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem nodeType (k : rule.NodeRule) :
    Initial.Reply (Full.Value (rule.decode (.Node k))) = Initial.Reply Full.Node :=
  congrArg (fun kind => Initial.Reply (Initial.ResultKind.interpret Full.Node Full.Delimited kind))
    (rule.decode_result (.Node k))

def nodeRun (src : Full.Read.Input) (d : Nat) (k : rule.NodeRule) (ctx : Initial.Context) (pos : Nat) :
    Initial.Reply Full.Node :=
  cast (nodeType k) (Full.Read.run (Full.incremental Full.driverRules) src d
    (rule.decode (.Node k)) ctx pos)

variable {src : Full.Read.Input} {d pos : Nat} {ctx : Initial.Context}
  {s t : full.Parser} {v : Reply}

def nodeLike : rule.NodeRule → Bool
  | .JsdocParameter => false
  | .JsxElement | .JsxChild | .JsxAttributeValue => false
  | .ReadonlyModifier | .OptionalModifier | .EntityName | .BindingElement | .ArrayElement
  | .ElementAccess | .ImportTypeAttributes => false
  | _ => true

def plainNode : rule.NodeRule → Bool
  | .JsdocParameterType => false
  | .TypeAliasBody => false
  | .Remap => false
  | .TupleElement | .TupleElementType | .NamedTupleMember | .RestType | .OptionalType
  | .TypePredicate | .AssertsPredicate | .TypeOrPredicate | .SignatureReturn
  | .ReturnAnnotation | .Annotation | .FunctionType | .ConstructorType => false
  | .PostfixType | .TypeOperator | .IntersectionType | .UnionType
  | .ConditionalType | .«Type» | .TypeArgument => false
  | .PrimaryType | .JsdocQuestionType | .JsdocNonNullableType => false
  | .Multiplicative | .Additive | .Shift | .Relational | .Equality | .BitwiseAnd
  | .BitwiseXor | .BitwiseOr | .LogicalAnd | .LogicalOr | .Expression => false
  | .ArrowFunction | .ConciseBody => false
  | .YieldExpression => false
  | .ConditionalExpression => false
  | .AssignmentExpression => false
  | .ForInit => false
  | .Initializer => false
  | .SpreadElement | .Property | .Argument => false
  | .BindingProperty => false
  | .ModuleSpecifier => false
  | .ModuleReference => false
  | .AttributeEntry => false
  | k => nodeLike k

theorem post_node (k : rule.NodeRule) (plain : plainNode k = true) :
    dispatch.StagePost (EntryRel src pos (rule.decode (.Node k))) s v t
      (Full.Read.run (Full.incremental Full.driverRules) src d (rule.decode (.Node k)) ctx pos) ↔
    dispatch.StagePost (NodeValue src) s v t (nodeRun src d k ctx pos) := by
  cases k <;> first | rfl | contradiction

private theorem cast_hit {α β : Type} {a : Initial.Reply α} {v : β} {stop : Nat}
    {tr : Initial.Derivation} (h : α = β)
    (hit : cast (congrArg Initial.Reply h) a = .hit v stop tr) :
    ∃ value, a = .hit value stop tr := by
  subst β
  exact ⟨v, hit⟩

theorem nodeRun_le {k : rule.NodeRule} {value : Full.Node} {stop : Nat}
    {tr : Initial.Derivation} (hit : nodeRun src d k ctx pos = .hit value stop tr) :
    pos ≤ stop := by
  have node : Full.Value (rule.decode (.Node k)) = Full.Node :=
    congrArg (Initial.ResultKind.interpret Full.Node Full.Delimited) (rule.decode_result (.Node k))
  obtain ⟨_, entry⟩ := cast_hit (a := Full.Read.run (Full.incremental Full.driverRules)
    src d (rule.decode (.Node k)) ctx pos) node hit
  exact Full.Read.run_hit_le entry

theorem nodeSegment {k : rule.NodeRule} {value : Full.Node} {stop : Nat}
    {tr : Initial.Derivation} (le : pos ≤ src.length)
    (hit : nodeRun src d k ctx pos = .hit value stop tr) :
    Initial.Doc.Logical src.bytes ctx.mode pos stop tr.tokens := by
  have node : Full.Value (rule.decode (.Node k)) = Full.Node :=
    congrArg (Initial.ResultKind.interpret Full.Node Full.Delimited) (rule.decode_result (.Node k))
  obtain ⟨_, entry⟩ := cast_hit (a := Full.Read.run (Full.incremental Full.driverRules)
    src d (rule.decode (.Node k)) ctx pos) node hit
  exact Full.Read.run_logical (src := src) le entry

theorem nodeProgress (k : rule.NodeRule) (strict : Full.ranks.strict (rule.decode (.Node k)) = true) :
    Full.ArrayProgress src (nodeRun src d k ctx) := by
  intro p value q tr valid hit
  have node : Full.Value (rule.decode (.Node k)) = Full.Node :=
    congrArg (Initial.ResultKind.interpret Full.Node Full.Delimited) (rule.decode_result (.Node k))
  obtain ⟨_, entry⟩ := cast_hit (a := Full.Read.run (Full.incremental Full.driverRules)
    src d (rule.decode (.Node k)) ctx p) node hit
  exact Full.Read.incremental_progress strict valid entry

end seedbed_typescript.parser.driver
