import Proofs.TypeScript.Obligations
import Spec.TypeScript.Full.DriverComplete

namespace Proofs.TypeScript

open Spec.TypeScript

def fullLabels (r : Rule) : List (Spec.TypeScript.Alternative r) :=
  match Initial.Graph.describe Full.grammar r with
  | .ok info => info.labels
  | .error _ => []

def ProofScope.full (r : Rule) : ProofScope := .selected r (fullLabels r)

namespace Recursive

def selected (r : Rule) : Bool := (Full.grammar r).isSome && !Full.available r

theorem selected_active {r : Rule} (target : selected r = true) : Full.driverRules r = true := by
  have pair := Bool.and_eq_true_iff.mp target
  have active := (Full.driver_covers_grammar r).trans pair.1
  cases onRule : Full.available r with
  | false => simpa [Full.activeRules, onRule] using active
  | true => simp [onRule] at pair

def implementation (r : Rule) : Implementation :=
  ⟨r, fullLabels r, .str `seedbed_typescript.parser.recursive ("parse_" ++ r.name)⟩

def obligation (r : Rule) : Obligation :=
  ⟨some (.full r), (implementation r).functionName.appendAfter "_spec",
    `Proofs.TypeScript.Parser.DriverEntries,
    .str `seedbed_typescript.coverage.recursive ("parse_" ++ r.name)⟩

def rules : List Rule := allRules.filter selected

def externalId (late : Bool) (r : Rule) (label : String) : String :=
  let id := r.name ++ "." ++ label
  if late && (ProofScope.initial r).labels.contains label then "full/" ++ id else id

end Recursive

def registeredImplementations : List (Bool × Implementation) :=
  implementations.map (fun entry => (false, entry)) ++ Recursive.rules.map fun r => (true, Recursive.implementation r)

def registeredObligations : List (Bool × Obligation) :=
  obligations.map (fun task => (false, task)) ++ Recursive.rules.map fun r => (true, Recursive.obligation r)

end Proofs.TypeScript
