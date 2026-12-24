import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ImportClauseExamples

private def parse (r : Rule) (text : String) (ctx : Initial.Context := .root .tsx) :=
  Initial.run grammar (Initial.ascii text) 16 r ctx 0

private def defaultName (text label : String) (phase : Option TokenKind) (start stop : Nat) : Bool :=
  match parse .import_clause text with
  | .hit (.mk s .importClause (.flag b (.optionalToken p _ (.optional (some n) (.optional none .nil)))) _) q tr =>
    s == ⟨0, stop⟩ && q == stop && n.span == ⟨start, stop⟩ && n.kind == .identifier &&
    p == phase && b == (phase == some .kwType) &&
    tr.marks.head? == some ⟨.import_clause, label, 0, stop⟩
  | _ => false

example : defaultName "type from 'm'" "ordinary" none 0 4 = true := by decide +kernel
example : defaultName "type from from 'm'" "type" (some .kwType) 5 9 = true := by decide +kernel
example : defaultName "type from = A" "type" (some .kwType) 5 9 = true := by decide +kernel
example : defaultName "type = A" "ordinary" none 0 4 = true := by decide +kernel
example : defaultName "t\\u0079pe X" "type" (some .kwType) 10 11 = true := by decide +kernel
example : defaultName "defer from 'm'" "ordinary" none 0 5 = true := by decide +kernel
example : defaultName "defer from from 'm'" "defer" (some .kwDefer) 6 10 = true := by decide +kernel
example : defaultName "defer = A" "ordinary" none 0 5 = true := by decide +kernel

example : (match parse .import_clause "defer, {}" with
    | .hit n 9 tr =>
      n.children.map Node.kind == [.identifier, .namedImports] &&
      tr.marks.contains ⟨.import_clause, "ordinary", 0, 9⟩ &&
      tr.marks.contains ⟨.named_bindings, "named", 6, 9⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_clause "defer\n* as ns" with
    | .hit n 13 tr =>
      n.preorder.map Node.kind == [.importClause, .namespaceImport, .identifier] &&
      tr.marks.take 3 == [⟨.import_clause, "defer", 0, 13⟩, ⟨.named_bindings, "namespace", 5, 13⟩,
        ⟨.namespace_import, "star", 5, 13⟩]
    | _ => false) = true := by decide +kernel

example : (match parse .import_clause "type {X,type Y}" with
    | .hit n 15 tr =>
      n.children.map Node.kind == [.namedImports] &&
      tr.marks.contains ⟨.import_clause, "type", 0, 15⟩ &&
      tr.marks.filter (fun m => m.rule == .import_specifier) ==
        [⟨.import_specifier, "value", 6, 7⟩, ⟨.import_specifier, "type", 8, 14⟩]
    | _ => false) = true := by decide +kernel

example : (match parse .named_bindings "{'x' as y}" with
    | .hit n 10 tr =>
      n.preorder.map Node.kind == [.namedImports, .importSpecifier, .stringLiteral, .identifier] &&
      tr.marks.contains ⟨.import_specifier, "alias", 1, 9⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_clause "'m'", parse .import_clause "defer 'm'", parse .named_bindings "x" with
    | .fail .miss, .fail .miss, .fail .miss => true
    | _, _, _ => false) = true := by decide +kernel

example : (match parse .namespace_import "* \\u0061s X", parse .namespace_import "* as if",
    parse .namespace_import "* as await" ((Initial.Context.root .ts).enter (.functionBody .asyncFunction)) with
    | .fail (.syntaxError 2), .fail (.syntaxError 5), .fail (.syntaxError 5) => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ImportClauseExamples
