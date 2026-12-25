import Lean.Data.Json
import Spec.TypeScript.Full.CheckIndexed
import Spec.TypeScript.Full.CheckRoles
import Spec.TypeScript.Lexical.Projection

open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Full

private def role : Slot → String
  | .child _ => "child"
  | .optional _ => "optional"
  | .many _ => "many"
  | .optionalMany _ => "optionalMany"
  | .token .. => "token"
  | .optionalToken .. => "optionalToken"
  | .derived _ .attributesAlias => "attributesAlias"
  | .flag _ => "flag"
  | .derived _ .identifier => "identifier"
  | .derived _ .spelling => "spelling"
  | .derived _ .number => "number"
  | .derived _ .numericFlags => "numericFlags"
  | .derived _ .bigint => "bigint"
  | .derived _ .string => "string"
  | .derived _ .templateText => "templateText"
  | .derived _ .templateRaw => "templateRaw"
  | .derived _ .templateFlags => "templateFlags"
  | .derived _ .templateExtended => "templateExtended"
  | .derived _ .absent => "absent"

private def schema := kinds.map fun k => (k.name, k.fieldKeys, k.layout.map fun s => (s.name, role s))

private def issueKey (r : Rule) (a : String) : String := r.name ++ "." ++ a

private def issueJson (i : SyntaxIssue) : Json :=
  .arr #[.str (issueKey i.rule i.alternative.val), toJson (i.span.start, i.span.stop), toJson i.priority]

private def markJson (m : Initial.Mark) : Json :=
  .arr #[.str (issueKey m.rule m.label), toJson m.start, toJson m.stop]

private def answers (found : List SyntaxIssue) (winner : Best) : Json :=
  .mkObj [("first", toJson ((firstIssue found).map issueJson)),
    ("stack", toJson (winner.map issueJson)), ("all", toJson (found.map issueJson))]

private def spanJson (n : Node) : Json := toJson (n.span.start, n.span.stop)

private def visitJson (v : Visit) : Json :=
  let edge : Json := match v.path with
    | [] => Json.null
    | p :: _ =>
      let slot := p.parent.kind.layout.findIdx fun s => s.name == p.role
      let key := CheckView.roleNames.findIdx fun r => r == p.role
      .arr #[spanJson p.parent, toJson slot, toJson key]
  .arr #[spanJson v.node, toJson v.path.length, edge]

private def perVisit (rules : RankedChecks) (env : CheckEnv) (entry : Visit × Nat) : Option Json :=
  let (v, index) := entry
  let hits := rules.filterMap (SyntaxCheck.issue env v)
  let environments := env.atNode v.node
  let regex := environments.map fun e =>
    if e.regexIssue.isSome then rules.filterMap (SyntaxCheck.issue e v) else hits
  if regex.all List.isEmpty then none else
    some (.arr #[toJson index, toJson (hits.map issueJson),
      toJson (regex.map fun found => found.map issueJson)])

private def result (active : CheckMask) (fixture : Bool) (src : Source) (kind : FileKind) : IO Json := do
  let .ok file := parseFile src kind | return .str "parse error"
  let all := candidates syntaxChecks file.env file.tree
  let rules := rankedChecks active
  let enabled := indexedIssues rules file.env file.tree
  let visits := file.tree.visits []
  let hints := sourceHints file.first
  let trace := file.trace.tokens.map fun t => (t.goal.name, t.row)
  let details := if fixture then
      [("marks", toJson (file.trace.marks.map markJson)),
       ("nodes", toJson (file.tree.preorder.map fun n => (n.kind.name, (n.span.start, n.span.stop))))]
    else []
  return .mkObj ([("suite", answers all file.stackCheck),
    ("active", answers enabled (checkActive active file.env file.tree)),
    ("visits", toJson (visits.map visitJson)),
    ("groups", toJson (visits.zipIdx.filterMap (perVisit rules file.env))),
    ("indicator", toJson (file.indicator.map spanJson)),
    ("hints", toJson (hints.dynamic, hints.importMeta)),
    ("reparsed", toJson (needsReparse file.first)), ("trace", toJson trace)] ++ details)

def main (ids : List String) : IO Unit := do
  let order := checkAlternatives.map fun (r, a) => issueKey r a
  let active : CheckMask := fun r a => ids.contains (issueKey r a)
  let header := Json.mkObj [("order", toJson order), ("schema", toJson schema)]
  IO.println header.compress
  for line in ← (← IO.getStdin).lines do
    let stage :: name :: fields := line.splitOn " " | throw (IO.userError "Missing check request")
    unless stage == "fixture" || stage == "syntax" do throw (IO.userError stage)
    let some kind := FileKind.ofName name | throw (IO.userError name)
    let some src := fields.mapM String.toNat? | throw (IO.userError "Expected decimal bytes")
    IO.println (← result active (stage == "fixture") src kind).compress
