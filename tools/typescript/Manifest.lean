import Proofs.TypeScript.Obligations
import Spec.TypeScript.Rules.Expressions
open Spec.TypeScript Spec.TypeScript.Initial

def modesText : Modes → String
  | .both => "ts,tsx"
  | .ts => "ts"
  | .tsx => "tsx"

open Lean in
private def labels (name : Name) : Elab.Tactic.TacticM Unit := do
  let info ← getConstInfoInduct name
  Elab.Tactic.closeMainGoal `labels (toExpr (info.ctors.map (·.getString!)))

def goals : List String := by run_tac labels ``Goal
def tokens : List String := by run_tac labels ``TokenKind

def ruleName (rule : Rule) : String := catalogue.2[rule.ctorIdx]'(by cases rule <;> decide)

def terminal (goal : Goal) (kind : TokenKind) : String :=
  let g := goals[goal.ctorIdx]'(by cases goal <;> decide)
  let k := tokens[kind.ctorIdx]'(by cases kind <;> decide)
  s!"{g}.{k}"

structure EntryInfo where
  labels : List String := []
  edges : List (String × String) := []

def edge (owner : Option String) (path : List String) (target : String) : Except String EntryInfo :=
  match owner with
  | none => .error s!"Untagged grammar edge to {target}"
  | some id => .ok { edges := [(id, String.intercalate ":" (path ++ [target]))] }

def inspect {r} (owner : Option String) (path : List String) :
    {α : Type} → Body r α → Except String EntryInfo
  | _, .here => .ok {}
  | _, .tok goal kind => edge owner path (terminal goal kind)
  | _, .ref callee => edge owner path (ruleName callee)
  | _, .seq a b | _, .choice a b => do
    let left ← inspect owner path a
    let right ← inspect owner path b
    return ⟨left.labels ++ right.labels, left.edges ++ right.edges⟩
  | _, .map _ a => inspect owner path a
  | _, .guard _ a => inspect owner (path ++ ["guard"]) a
  | _, .look a => inspect owner (path ++ ["look"]) a
  | _, .attempt a => inspect owner (path ++ ["attempt"]) a
  | _, .cut a => inspect owner (path ++ ["cut"]) a
  | _, .many a => inspect owner (path ++ ["many"]) a
  | _, .tag name a => do
    if owner.isSome || path.contains "look" then
      throw s!"Nested or lookahead-only tag {name.val}"
    let info ← inspect (some name.val) path a
    if info.edges.isEmpty then throw s!"Empty alternative {name.val}"
    return { info with labels := [name.val] }

private def untagged : Body .annotation Node := .ref .type
private def tagged : Body .annotation Node := .tag ⟨"colon", by decide⟩ untagged

example : (inspect none [] untagged).toOption.isSome = false := by decide
example : (inspect none [] tagged.look).toOption.isSome = false := by decide
example : (inspect none [] tagged).toOption.isSome = true := by decide

def describe (rule : Rule) : IO EntryInfo := do
  let some body := expressionGrammar rule | return {}
  match inspect none [] body with
  | .error message => throw (IO.userError s!"{ruleName rule} {message}")
  | .ok info =>
    unless !info.labels.isEmpty && info.labels.Nodup do
      throw (IO.userError s!"Missing or duplicate tags for {ruleName rule}")
    return info

def main : IO Unit := do
  let mut rows := []
  for (key, rule) in inventory do
    let info ← describe rule
    for a in rule.alts do
      let edges := info.edges.filterMap fun (label, target) =>
        if label == a.label then some target else none
      let status := if rule = .line_terminator_sequence then "lexical"
        else if a.label ∈ info.labels then "initial" else "pending"
      let calls := if edges.isEmpty then "-" else String.intercalate "," edges
      rows := s!"{key}.{a.label}\t{modesText a.modes}\t{a.owner}\t{status}\t{calls}" :: rows
  IO.println "id\tmodes\towner\tbody\tedges"
  for row in rows.mergeSort do IO.println row
  IO.println "\nrule\tproof\tmodule\twitness"
  for task in Proofs.TypeScript.obligations do
    let rule := task.rule.elim "-" ruleName
    IO.println s!"{rule}\t{task.proofName}\t{task.proofModule}\t{task.witnessName}"
