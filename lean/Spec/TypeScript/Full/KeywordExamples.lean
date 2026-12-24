import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.KeywordExamples

open Initial (Failure Reply ascii run)

private def probe (r : Rule) (text : String) (pos : Nat := 0) :=
  run grammar (ascii text) 3 r ⟨.tsx, { awaitContext := true }⟩ pos

private def flags : Flags := { awaitContext := true }

private def leaf (ans : Reply Node) (label : String) (kind : Kind) (token : TokenKind)
    (span : Span) : Bool :=
  match ans with
  | .hit n q ⟨[t], m :: _⟩ =>
    n.kind == kind && n.span == span && n.flags == flags && q == span.stop &&
    t == ⟨token, span, [], .normal, .plain⟩ && m.label == label && m.start == span.start && m.stop == q
  | _ => false

example : leaf (probe .this_expression "this") "keyword" .thisKeyword .kwThis ⟨0, 4⟩ := by decide +kernel
example : leaf (probe .super_keyword "new super" 4) "token" .superKeyword .kwSuper ⟨4, 9⟩ := by
  decide +kernel
example : leaf (probe .super_expression "super (") "call" .superKeyword .kwSuper ⟨0, 5⟩ := by decide +kernel
example : leaf (probe .super_expression "super.x") "property" .superKeyword .kwSuper ⟨0, 5⟩ := by
  decide +kernel
example : leaf (probe .super_expression "super[") "element" .superKeyword .kwSuper ⟨0, 5⟩ := by decide +kernel
example : leaf (probe .import_head "import(") "arguments" .importKeyword .kwImport ⟨0, 6⟩ := by
  decide +kernel
example : leaf (probe .import_head "import<T>") "angle" .importKeyword .kwImport ⟨0, 6⟩ := by decide +kernel
example : leaf (probe .identifier_or_keyword "class") "name" .identifier .kwClass ⟨0, 5⟩ := by
  decide +kernel
example : leaf (probe .identifier_or_keyword "#x") "hash" .identifier .privateIdentifier ⟨0, 2⟩ := by
  decide +kernel

private def metaCase (text label : String) (keyword : TokenKind) (name : Token) : Bool :=
  match (probe .meta_property text : Reply Node) with
  | .hit (.mk span .metaProperty (.token key _ (.child n .nil)) f) stop ⟨[k, dot, t], mark :: _⟩ =>
    key == keyword && k.kind == keyword && dot.kind == .dot && t == name &&
    span == ⟨0, stop⟩ && stop == name.span.stop && n.span == name.span && n.kind == .identifier &&
    f == flags && n.flags == flags && mark == ⟨.meta_property, label, 0, stop⟩
  | _ => false

example : metaCase "new. \\u{61}" "new" .kwNew
    ⟨.identifier, ⟨5, 11⟩, [⟨.space, ⟨4, 5⟩⟩], .normal, ⟨false, true⟩⟩ := by decide +kernel
example : metaCase "new.#x" "new" .kwNew ⟨.privateIdentifier, ⟨4, 6⟩, [], .normal, .plain⟩ := by
  decide +kernel
example : metaCase "import.meta" "import" .kwImport ⟨.identifier, ⟨7, 11⟩, [], .normal, .plain⟩ := by
  decide +kernel

private def failure : Reply Node → Option Failure
  | .fail reason => some reason
  | .hit .. => none

example : failure (probe .super_expression "this") = some .miss := by decide +kernel
example : ["super", "super?.x", "super<T>()"].all (fun s =>
    failure (probe .super_expression s) == some (.syntaxError 5)) := by decide +kernel
example : failure (probe .import_head "import.") = some .miss := by decide +kernel
example : failure (probe .import_head "import<<") = some .miss := by decide +kernel
example : failure (probe .meta_property "new X") = some .miss := by decide +kernel
example : failure (probe .meta_property "new.") = some (.syntaxError 4) := by decide +kernel
example : failure (probe .meta_property "import.") = some (.syntaxError 7) := by decide +kernel
example : failure (probe .meta_property "new.#1") = some (.lexical ⟨.unexpectedByte, 4⟩) := by
  decide +kernel

end Spec.TypeScript.Full.KeywordExamples
