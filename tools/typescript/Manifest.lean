import Proofs.TypeScript.Obligations
import Spec.TypeScript.Checks
import Spec.TypeScript.Grammar
import Spec.TypeScript.Lexical.Bodies
import Spec.TypeScript.Lexical.Projection
open Spec.TypeScript Spec.TypeScript.Initial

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

def terminal (goal : Goal) (kind : TokenKind) : String :=
  s!"{goal.name}.{kind.name}"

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
  | _, .peek goal => edge owner path s!"{goal.name}.peek"
  | _, .name goal role => edge owner path s!"{goal.name}.{role.label}"
  | _, .ref callee => edge owner path (ruleName callee)
  | _, .seq a b | _, .choice a b => do
    let left ← inspect owner path a
    let right ← inspect owner path b
    return ⟨left.labels ++ right.labels, left.edges ++ right.edges⟩
  | _, .map _ a => inspect owner path a
  | _, .within scope a => inspect owner (path ++ [s!"scope({scopeLabel scope})"]) a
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
example : ((inspect (r := .jsx_attribute) (some "expression") [] (.name .jsxTag .property)).toOption.map
    EntryInfo.edges) = some [("expression", "jsxTag.propertyName")] := by decide +kernel

example : ((inspect (r := .statement) (some "expression") []
    (.seq (.peek .normal) (.look (.peek .normal)))).toOption.map EntryInfo.edges) =
    some [("expression", "normal.peek"), ("expression", "look:normal.peek")] := by decide +kernel

private def scopedPeek : Body .type Token :=
  .within .type (.guard (fun _ t => t.kind == .less) (.peek .typeDelimiter))

example : ((inspect (some "reference") [] scopedPeek).toOption.map EntryInfo.edges) =
    some [("reference", "scope(type):guard:typeDelimiter.peek")] := by decide +kernel

example : ((inspect (some "colon") []
    (.seq (.look (.within (.parameters .asyncGenerator) (.within .type untagged))) untagged)).toOption.map
    EntryInfo.edges) = some [("colon", "look:scope(parametersAsyncGenerator):scope(type):type"),
      ("colon", "type")] := by decide +kernel

private def scopedToken : Body .expression Unit :=
  .within (.classBody true) (.look (.within (.functionBody .ordinary) (.tok .normal .identifier)))

example : ((inspect (some "assignment") [] scopedToken).toOption.map EntryInfo.edges) =
    some [("assignment", "scope(classBodyExported):look:scope(functionBodyOrdinary):normal.identifier")] :=
  by decide +kernel

example : (inspect none [] (.look (.within (.conciseArrow false) tagged))).toOption.isSome = false :=
  by decide +kernel

def describe (rule : Rule) : IO EntryInfo := do
  let some body := grammar rule | return {}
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
      let checked := nodeChecks.any fun c => decide (c.rule = rule) && c.alternative.val == a.label
      let lexical := decide ((rule, a.label) ∈ lexicalAlternatives)
      let parsed := info.labels.contains a.label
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
