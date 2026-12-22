import Proofs.TypeScript.Obligations
import Spec.TypeScript.Checks
import Spec.TypeScript.Full.Checks
import Spec.TypeScript.Full.FileBodies
import Spec.TypeScript.Full.Grammar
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
  | .terminator => "terminator"
  | .access => "access"
  | .chain => "chain"
  | .lexical => "lexical"
  | .check => "check"
  | .file => "file"

private def functionSuffix : FunctionKind → String
  | .ordinary => "Ordinary"
  | .generator => "Generator"
  | .asyncFunction => "AsyncFunction"
  | .asyncGenerator => "AsyncGenerator"

private def scopeLabel : Scope → String
  | .declarationHead exported isAsync =>
    let name := match exported with
      | none => "Local"
      | some false => "Exported"
      | some true => "Default"
    "declarationHead" ++ name ++ (if isAsync then "Async" else "Sync")
  | .functionName kind => "functionName" ++ functionSuffix kind
  | .parameters kind => "parameters" ++ functionSuffix kind
  | .indexParameters => "indexParameters"
  | .parameterModifiers => "parameterModifiers"
  | .parameterBinding => "parameterBinding"
  | .typeParameterModifiers => "typeParameterModifiers"
  | .functionBody kind => "functionBody" ++ functionSuffix kind
  | .conciseArrow false => "conciseArrowSync"
  | .conciseArrow true => "conciseArrowAsync"
  | .classBody false => "classBodyUnexported"
  | .classBody true => "classBodyExported"
  | .classModifiers => "classModifiers"
  | .classMember mods =>
    "classMember" ++ (if mods.isAsync then "Async" else "Sync") ++
      (if mods.declared then "Declared" else "") ++ (if mods.accessor then "Accessor" else "")
  | .classNamed => "classNamed"
  | .objectMember => "objectMember"
  | .fieldInitializer => "fieldInitializer"
  | .staticBlock => "staticBlock"
  | .jsx .expression => "jsxExpression"
  | .jsx .unary => "jsxUnary"
  | .jsx .attribute => "jsxAttribute"
  | .jsx (.child _) => "jsxChild"
  | .type => "type"
  | .conditionalBound => "conditionalBound"
  | .conditionalArm => "conditionalArm"
  | .signatureReturn => "signatureReturn"
  | .typeProbe => "typeProbe"
  | .jsdoc => "jsdoc"
  | .disallowIn => "disallowIn"
  | .allowIn => "allowIn"
  | .expression => "expression"
  | .decorator => "decorator"
  | .conditionalTrue => "conditionalTrue"
  | .freshAssignment => "freshAssignment"
  | .strict => "strict"
  | .ambient => "ambient"
  | .withStatement => "withStatement"
  | .exportBody => "exportBody"

private def stepText : Step → String
  | .scope value => s!"scope({scopeLabel value})"
  | .guard => "guard"
  | .validate => "validate"
  | .look => "look"
  | .attempt => "attempt"
  | .cut => "cut"
  | .many => "many"
  | .through => "through"
  | .suffix => "suffix"
  | .scopedSeq => "scopedSeq"

private def targetText : Target → String
  | .numberAhead => "normal.numberAhead"
  | .stringAhead => "normal.stringAhead"
  | .malformedToken => "normal.malformedToken"
  | .peek goal => s!"{goal.name}.peek"
  | .tok goal kind => s!"{goal.name}.{kind.name}"
  | .name goal role => s!"{goal.name}.{role.label}"
  | .ref rule => rule.name

private def edgesFor {r} (label : String) (info : Info r) : List String :=
  info.edges.filterMap fun e =>
    if e.label.val == label then some (String.intercalate ":" (e.path.map stepText ++ [targetText e.target]))
    else none

private def sample {r α} (label : Spec.TypeScript.Alternative r) (body : Body r α) : Option (List String) :=
  (Graph.inspect none [] (.tag label body)).toOption.map (edgesFor label.val)

example : sample (r := .jsx_attribute) ⟨"expression", by decide⟩ (.name .jsxTag .property) =
    some ["jsxTag.propertyName"] := by decide +kernel

example : sample (r := .type_argument) ⟨"type", by decide⟩ (.look (.seq (tok .minus) .numberAhead)) =
    some ["look:normal.minus", "look:normal.numberAhead"] := by decide +kernel

example : sample (r := .type_argument) ⟨"type", by decide⟩ (.look .malformedToken) =
    some ["look:normal.malformedToken"] := by decide +kernel

example : sample (r := .class_element) ⟨"modifiers", by decide⟩
    (.scopedSeq (fun (t : Token) => .classBody (t.kind == .kwExport)) (tok .kwExport) (.ref .class_body)) =
    some ["normal.kwExport", "scopedSeq:class_body"] := by decide +kernel

example : sample (r := .statement) ⟨"expression", by decide⟩
    (.seq (.peek .normal) (.look (.peek .normal))) =
    some ["normal.peek", "look:normal.peek"] := by decide +kernel

example : sample (r := .assignment_expression) ⟨"assign", by decide⟩
    (.within .expression (.suffix (fun _ _ => false) (.ref .conditional_expression)
      (.cut (.ref .assignment_expression)))) =
    some ["scope(expression):conditional_expression", "scope(expression):suffix:cut:assignment_expression"] :=
  by decide +kernel

private def taggedSuffix : Form (fun _ => Token) .assignment_expression (Token × Option Token) :=
  .suffix (fun _ _ => true)
    (.tag ⟨"conditional", by decide⟩ (.ref .conditional_expression))
    (.tag ⟨"assign", by decide⟩ (.ref .assignment_operator))

example : ((Graph.inspect none [] taggedSuffix).toOption.map fun info =>
    (edgesFor "conditional" info, edgesFor "assign" info)) =
    some (["conditional_expression"], ["suffix:assignment_operator"]) := by decide +kernel

example : sample (r := .statement) ⟨"expression", by decide⟩
    (.within .withStatement (.ref .expression)) =
    some ["scope(withStatement):expression"] := by decide +kernel

example : sample (r := .type) ⟨"reference", by decide⟩
    (.within .type (.guard (fun _ (t : Token) => t.kind == .less) (.peek .typeDelimiter))) =
    some ["scope(type):guard:typeDelimiter.peek"] := by decide +kernel

example : sample (r := .unary_expression) ⟨"update", by decide⟩
    (.validate (fun _ _ => some 0) (.seq (.ref .update_expression) (.look (.peek .normal)))) =
    some ["validate:update_expression", "validate:look:normal.peek"] := by decide +kernel

example : sample (r := .annotation) ⟨"colon", by decide⟩
    (.seq (.look (.within (.parameters .asyncGenerator) (.within .type (.ref .type)))) (.ref .type)) =
    some ["look:scope(parametersAsyncGenerator):scope(type):type", "type"] := by decide +kernel

example : sample (r := .expression) ⟨"assignment", by decide⟩
    (.within (.classBody true) (.look (.within (.functionBody .ordinary) (.tok .normal .identifier)))) =
    some ["scope(classBodyExported):look:scope(functionBodyOrdinary):normal.identifier"] := by decide +kernel

private def parserEntry {r : Rule} (label : String) (initial full : Info r) : String × String :=
  let early := edgesFor label initial
  let late := edgesFor label full
  match early, late with
  | [], [] => ("pending", "-")
  | _, [] => ("initial", String.intercalate "," early)
  | [], _ => ("full", String.intercalate "," late)
  | _, _ => ("shared", String.intercalate "," early ++ "|" ++ String.intercalate "," late)

private def accessInfo (target : Target) : Info .left_hand_side :=
  let label : Spec.TypeScript.Alternative .left_hand_side := ⟨"property", by decide⟩
  ⟨[label], [⟨label, [], target⟩]⟩

example : parserEntry "property" (accessInfo (.tok .normal .dot)) (accessInfo (.peek .normal)) =
    ("shared", "normal.dot|normal.peek") := by decide +kernel
example : parserEntry "property" {} (accessInfo (.ref .type)) =
    ("full", "type") := by decide +kernel
example : parserEntry "call" {} (accessInfo (.ref .type)) =
    ("pending", "-") := by decide +kernel

private def describeGrammar {Out} (g : Grammar Out) (rule : Rule) : IO (Info rule) :=
  match Graph.describe g rule with
  | .error message => throw (IO.userError s!"{rule.name} {message}")
  | .ok info => pure info

def main : IO Unit := do
  let mut rows := []
  for (key, rule) in inventory do
    let initial ← describeGrammar grammar rule
    let full ← describeGrammar Full.grammar rule
    for a in rule.alts do
      let (stage, calls) := parserEntry a.label initial full
      let initialCheck := nodeChecks.any fun c => decide (c.rule = rule) && c.alternative.val == a.label
      let fullCheck := (rule == .jsdoc_type_check && Full.jsdocChecks.any (·.alternative.val == a.label)) ||
        (rule == .enum_member_check && Full.enumMemberChecks.any (·.alternative.val == a.label))
      let checked := initialCheck || fullCheck
      let lexical := decide ((rule, a.label) ∈ lexicalAlternatives)
      let file := decide ((rule, a.label) ∈ Full.fileAlternatives)
      let phases := [checked, lexical, file, stage != "pending"]
      if (phases.filter id).length > 1 then
        throw (IO.userError s!"Multiple phases for {key}.{a.label}")
      let status := if checked then "check" else if lexical then "lexical" else if file then "file" else stage
      rows := s!"{key}.{a.label}\t{modesText a.modes}\t{a.owner}\t{status}\t{calls}" :: rows
  IO.println "id\tmodes\towner\tbody\tedges"
  for row in rows.mergeSort do IO.println row
  IO.println "\nrule\tproof\tmodule\twitness"
  for task in Proofs.TypeScript.obligations do
    let scope := match task.scope with
      | none => "-"
      | some (.whole rule) => rule.name
      | some s@(.selected rule _) =>
        String.intercalate "," (s.labels.map fun label => s!"{rule.name}.{label}")
    IO.println s!"{scope}\t{task.proofName}\t{task.proofModule}\t{task.witnessName}"
  IO.println "\nid\tfunction"
  let functions := Proofs.TypeScript.implementations.flatMap fun entry =>
    entry.choices.map fun choice => s!"{entry.rule.name}.{choice.val}\t{entry.functionName}"
  for row in functions.mergeSort do IO.println row
  IO.println "\nrule\tresult"
  let results := inventory.map fun (name, rule) => s!"{name}\t{resultText (resultKind rule)}"
  for row in results.mergeSort do IO.println row
