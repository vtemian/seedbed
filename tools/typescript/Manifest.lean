import Proofs.TypeScript.Obligations
import Spec.TypeScript.Checks
import Spec.TypeScript.Grammar
import Spec.TypeScript.Graph
import Spec.TypeScript.Lexical.Bodies
import Spec.TypeScript.Lexical.Projection
open Spec.TypeScript Spec.TypeScript.Initial
open Spec.TypeScript.Initial.Graph

def modesText : Modes → String
  | .both => "ts,tsx"
  | .ts => "ts"
  | .tsx => "tsx"

def resultText : ResultKind → String
  | .node => "node"
  | .items => "items"
  | .delimited => "delimited"
  | .lexical => "lexical"
  | .check => "check"

private def functionSuffix : FunctionKind → String
  | .ordinary => "Ordinary"
  | .generator => "Generator"
  | .asyncFunction => "AsyncFunction"
  | .asyncGenerator => "AsyncGenerator"

private def scopeLabel : Scope → String
  | .parameters kind => "parameters" ++ functionSuffix kind
  | .functionBody kind => "functionBody" ++ functionSuffix kind
  | .conciseArrow false => "conciseArrowSync"
  | .conciseArrow true => "conciseArrowAsync"
  | .classBody false => "classBodyUnexported"
  | .classBody true => "classBodyExported"
  | .fieldInitializer => "fieldInitializer"
  | .staticBlock => "staticBlock"
  | .type => "type"
  | .conditionalBound => "conditionalBound"
  | .conditionalArm => "conditionalArm"
  | .disallowIn => "disallowIn"
  | .allowIn => "allowIn"
  | .expression => "expression"
  | .decorator => "decorator"
  | .conditionalTrue => "conditionalTrue"
  | .strict => "strict"
  | .ambient => "ambient"

def ruleName (rule : Rule) : String := catalogue.2[rule.ctorIdx]'(by cases rule <;> decide)

private def stepText : Step → String
  | .scope value => s!"scope({scopeLabel value})"
  | .guard => "guard"
  | .look => "look"
  | .attempt => "attempt"
  | .cut => "cut"
  | .many => "many"

private def targetText : Target → String
  | .peek goal => s!"{goal.name}.peek"
  | .tok goal kind => s!"{goal.name}.{kind.name}"
  | .name goal role => s!"{goal.name}.{role.label}"
  | .ref rule => ruleName rule

private def edgesFor {r} (label : String) (info : Info r) : List String :=
  info.edges.filterMap fun e =>
    if e.label.val == label then some (String.intercalate ":" (e.path.map stepText ++ [targetText e.target]))
    else none

private def sample {r α} (label : Spec.TypeScript.Alternative r) (body : Body r α) : Option (List String) :=
  (Graph.inspect none [] (.tag label body)).toOption.map (edgesFor label.val)

example : sample (r := .jsx_attribute) ⟨"expression", by decide⟩ (.name .jsxTag .property) =
    some ["jsxTag.propertyName"] := by decide +kernel

example : sample (r := .statement) ⟨"expression", by decide⟩
    (.seq (.peek .normal) (.look (.peek .normal))) =
    some ["normal.peek", "look:normal.peek"] := by decide +kernel

example : sample (r := .type) ⟨"reference", by decide⟩
    (.within .type (.guard (fun _ (t : Token) => t.kind == .less) (.peek .typeDelimiter))) =
    some ["scope(type):guard:typeDelimiter.peek"] := by decide +kernel

example : sample (r := .annotation) ⟨"colon", by decide⟩
    (.seq (.look (.within (.parameters .asyncGenerator) (.within .type (.ref .type)))) (.ref .type)) =
    some ["look:scope(parametersAsyncGenerator):scope(type):type", "type"] := by decide +kernel

example : sample (r := .expression) ⟨"assignment", by decide⟩
    (.within (.classBody true) (.look (.within (.functionBody .ordinary) (.tok .normal .identifier)))) =
    some ["scope(classBodyExported):look:scope(functionBodyOrdinary):normal.identifier"] := by decide +kernel

def main : IO Unit := do
  let mut rows := []
  for (key, rule) in inventory do
    let info ← match Graph.describe grammar rule with
      | .error message => throw (IO.userError s!"{ruleName rule} {message}")
      | .ok info => pure info
    for a in rule.alts do
      let edges := edgesFor a.label info
      let checked := nodeChecks.any fun c => decide (c.rule = rule) && c.alternative.val == a.label
      let lexical := decide ((rule, a.label) ∈ lexicalAlternatives)
      let parsed := info.labels.any fun label => label.val == a.label
      if checked && (parsed || lexical) || parsed && lexical then
        throw (IO.userError s!"Multiple phases for {key}.{a.label}")
      let status := if checked then "check"
        else if lexical then "lexical"
        else if parsed then "initial" else "pending"
      let calls := if edges.isEmpty then "-" else String.intercalate "," edges
      rows := s!"{key}.{a.label}\t{modesText a.modes}\t{a.owner}\t{status}\t{calls}" :: rows
  IO.println "id\tmodes\towner\tbody\tedges"
  for row in rows.mergeSort do IO.println row
  IO.println "\nrule\tproof\tmodule\twitness"
  for task in Proofs.TypeScript.obligations do
    let scope := match task.scope with
      | none => "-"
      | some (.whole rule) => ruleName rule
      | some s@(.selected rule _) =>
        String.intercalate "," (s.labels.map fun label => s!"{ruleName rule}.{label}")
    IO.println s!"{scope}\t{task.proofName}\t{task.proofModule}\t{task.witnessName}"
  IO.println "\nid\tfunction"
  let functions := Proofs.TypeScript.implementations.flatMap fun entry =>
    entry.choices.map fun choice => s!"{ruleName entry.rule}.{choice.val}\t{entry.functionName}"
  for row in functions.mergeSort do IO.println row
  IO.println "\nrule\tresult"
  let results := inventory.map fun (name, rule) => s!"{name}\t{resultText (resultKind rule)}"
  for row in results.mergeSort do IO.println row
