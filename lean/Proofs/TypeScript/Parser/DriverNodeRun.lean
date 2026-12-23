import Proofs.TypeScript.Parser.DriverLoop
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem nodeType (k : rule.NodeRule) :
    Initial.Reply (Full.Value (rule.decode (.Node k))) = Initial.Reply Full.Node :=
  congrArg (fun kind => Initial.Reply (Initial.ResultKind.interpret Full.Node Full.Delimited kind))
    (rule.decode_result (.Node k))

def nodeRun (src : Source) (d : Nat) (k : rule.NodeRule) (ctx : Initial.Context) (pos : Nat) :
    Initial.Reply Full.Node :=
  cast (nodeType k) (Initial.run (Full.incremental Full.driverRules) src d
    (rule.decode (.Node k)) ctx pos)

variable {src : Source} {d pos : Nat} {ctx : Initial.Context}
  {s t : full.Parser} {v : Reply}

def plainNode : rule.NodeRule → Bool
  | .ReadonlyModifier | .OptionalModifier | .EntityName | .BindingElement | .ArrayElement => false
  | _ => true

theorem post_node (k : rule.NodeRule) (plain : plainNode k = true) :
    dispatch.StagePost (EntryRel src (rule.decode (.Node k))) s v t
      (Initial.run (Full.incremental Full.driverRules) src d (rule.decode (.Node k)) ctx pos) ↔
    dispatch.StagePost (NodeValue src) s v t (nodeRun src d k ctx pos) := by
  cases k <;> first | rfl | contradiction

end seedbed_typescript.parser.driver
