import Lean.Data.Json
import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.TreeExamples
import Spec.TypeScript.Lexical.LiteralProjection
import Spec.TypeScript.Lexical.Replay
open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Full
open Spec.TypeScript.Initial (Items)

private def role : Slot → String
  | .child _ => "child"
  | .optional _ => "optional"
  | .many _ => "many"
  | .optionalMany _ => "optionalMany"
  | .flag _ => "flag"
  | .derived _ .identifier => "identifier"
  | .derived _ .spelling => "spelling"
  | .derived _ .number => "number"
  | .derived _ .numericFlags => "numericFlags"
  | .derived _ .bigint => "bigint"
  | .derived _ .string => "string"
  | .derived _ .absent => "absent"

private def schema := kinds.map fun k => (k.name, k.layout.map fun s => (s.name, role s))

private def rangeJson (span : Span) : Json := toJson (span.start, span.stop)

private def flagsJson (f : Flags) : Json := .mkObj [
  ("ambient", toJson f.ambient), ("optionalChain", toJson f.optionalChain),
  ("disallowIn", toJson f.disallowIn), ("yieldContext", toJson f.yieldContext),
  ("decorator", toJson f.decorator), ("awaitContext", toJson f.awaitContext),
  ("disallowConditionalTypes", toJson f.disallowConditionalTypes),
  ("inWithStatement", toJson f.inWithStatement)]

private def spelling (src : Source) (span : Span) : IO String := do
  let bytes := ByteArray.mk ((span.bytes src).map Nat.toUInt8).toArray
  let some raw := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8 spelling")
  return raw

private def derivedJson (src : Source) (span : Span) (value : Derived) : IO Json := do
  match value with
  | .absent => return .null
  | .spelling | .number => return .str (← spelling src span)
  | .numericFlags =>
    let some n := replayNumber src span | throw (IO.userError "Invalid numeric literal span")
    return toJson (numericFlags n)
  | .bigint =>
    let some _ := replayBigInt src span | throw (IO.userError "Invalid BigInt literal span")
    return .str (← spelling src span)
  | .string =>
    let some s := replayStringLiteral src span | throw (IO.userError "Invalid string literal span")
    return toJson (← spelling src span, s.value)
  | .identifier =>
    let some values := replayName src span.start span.stop
      | throw (IO.userError "Invalid identifier spelling")
    if values.isEmpty then throw (IO.userError "Empty identifier")
    let chars ← values.mapM fun v =>
      if h : v.isValidChar then pure (Char.ofNatAux v h)
      else throw (IO.userError "Invalid identifier scalar")
    return toJson (← spelling src span, String.ofList chars)

private def itemsJson (xs : Items Node) (visit : (x : Node) → x ∈ xs.values → IO Json) :
    IO Json := do
  let values ← xs.values.attach.mapM fun x => visit x.val x.property
  return .mkObj [("span", rangeJson xs.span), ("values", toJson values),
    ("trailingComma", toJson xs.trailingComma)]

private def fieldsJson (src : Source) (span : Span) :
    {layout : List Slot} → (fs : Fields Node layout) →
    ((x : Node) → x ∈ fs.children → IO Json) → IO (List (String × Json))
  | _, .nil, _ => pure []
  | .child name :: _, .child x rest, visit => do
    let v ← visit x (by simp [Fields.children])
    let tail ← fieldsJson src span rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .optional name :: _, .optional none rest, visit => do
    return (name, .null) :: (← fieldsJson src span rest visit)
  | .optional name :: _, .optional (some x) rest, visit => do
    let v ← visit x (by simp [Fields.children])
    let tail ← fieldsJson src span rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .many name :: _, .many xs rest, visit => do
    let v ← itemsJson xs fun x h => visit x (by simp [Fields.children, h])
    let tail ← fieldsJson src span rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .optionalMany name :: _, .optionalMany none rest, visit => do
    return (name, .null) :: (← fieldsJson src span rest visit)
  | .optionalMany name :: _, .optionalMany (some xs) rest, visit => do
    let v ← itemsJson xs fun x h => visit x (by simp [Fields.children, h])
    let tail ← fieldsJson src span rest fun y h => visit y (by simp [Fields.children, h])
    return (name, v) :: tail
  | .flag name :: _, .flag b rest, visit => do
    return (name, .bool b) :: (← fieldsJson src span rest visit)
  | .derived name value :: _, .derived rest, visit => do
    return (name, ← derivedJson src span value) :: (← fieldsJson src span rest visit)

private def treeJson (src : Source) : Node → IO Json
  | .mk span kind fields flags => do
    let values ← fieldsJson src span fields fun child _ => treeJson src child
    return .mkObj [("kind", .str kind.name), ("span", rangeJson span),
      ("flags", flagsJson flags), ("fields", toJson values)]
termination_by root => sizeOf root
decreasing_by apply Node.child_lt; assumption

private def literalSources : List (String × String) :=
  [("null", "  null /*end*/"), ("true", "true;"), ("false", "/*🍐*/false"),
   ("number", "0xF_F;"), ("number", " 1_2.3e-4"), ("number", ".25\n;"),
   ("bigint", "0b1_0n"), ("bigint", "99_999n;"),
   ("string", "'\\uD800';"), ("string", "\"π\\u{1F350}\""),
   ("regex", "/=x/g"), ("regex", " /*x*/ /[/]\\/b/i;")]

private def literalFile (name text label : String) : IO Json := do
  let src := Spec.Lexical.utf8_text text
  let some kind := FileKind.ofName name | throw (IO.userError s!"Unknown file kind {name}")
  let ctx := Initial.Context.forFile kind false
  let call := Initial.run grammar src (ranks.fuel src)
  let .hit leaf pos first := call .literal ctx 0 | throw (IO.userError s!"No literal in {text}")
  unless first.marks == [⟨.literal, label, 0, pos⟩] && first.tokens.length == 1 do
    throw (IO.userError s!"Unexpected literal trace for {text}")
  let .hit _ stop last := call .terminator ctx pos | throw (IO.userError s!"No terminator in {text}")
  let .ok eof := Initial.scan src stop .normal ctx.mode | throw (IO.userError s!"Missing EOF in {text}")
  unless eof.kind == .eof do throw (IO.userError s!"Unconsumed input in {text}")
  let stmt := Node.inContext ctx ⟨leaf.span.start, stop⟩ .expressionStatement (.child leaf .nil)
  let statements : Items Node := ⟨⟨0, stop⟩, [stmt], false⟩
  let endToken := Node.inContext ctx eof.span .endOfFileToken .nil
  let file := Node.inContext ctx ⟨0, eof.span.stop⟩ .sourceFile (.many statements (.child endToken .nil))
  let trace := (first.tokens ++ last.tokens ++ [eof]).map fun t => (t.goal.name, t.row)
  return .mkObj [("name", .str name), ("text", .str text), ("label", .str label),
    ("tree", ← treeJson src file), ("trace", toJson trace)]

def main : IO Unit := do
  let cases ← Examples.files.mapM fun (name, text, node) => do
    let tree ← treeJson (Spec.Lexical.utf8_text text) node
    return Json.mkObj [("name", .str name), ("text", .str text), ("tree", tree)]
  let contexts := Examples.contexts.map fun (name, text, flags) =>
    Json.mkObj [("name", .str name), ("text", .str text), ("flags", flagsJson flags)]
  let mut literals := #[]
  for ext in ["ts", "tsx", "d.ts"] do
    for (label, text) in literalSources do
      let name := s!"literal{literals.size}.{ext}"
      literals := literals.push (← literalFile name text label)
  IO.println (Json.mkObj [("schema", toJson schema), ("cases", toJson cases), ("literals", .arr literals),
    ("contexts", toJson contexts)]).compress
