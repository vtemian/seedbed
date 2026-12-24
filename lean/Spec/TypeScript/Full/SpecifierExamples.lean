import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.SpecifierExamples

private def parse (r : Rule) (text : String) :=
  Initial.run grammar (Initial.ascii text) 12 r (.root .tsx) 0

private def imported (text label : String) (typed : Bool) (key : Option Span) (start : Nat) : Bool :=
  match parse .import_specifier text with
  | .hit (.mk s .importSpecifier (.flag b (.optional prop (.child name .nil))) _) stop tr =>
    stop == text.length && s == ⟨0, stop⟩ && b == typed && prop.map Node.span == key &&
    name.kind == .identifier && name.span == ⟨start, stop⟩ &&
    tr.marks.head? == some ⟨.import_specifier, label, 0, stop⟩
  | _ => false

example : imported "type" "value" false none 0 = true := by decide +kernel
example : imported "type as" "type" true none 5 = true := by decide +kernel
example : imported "type as X" "alias" false (some ⟨0, 4⟩) 8 = true := by decide +kernel
example : imported "type as as" "alias" false (some ⟨0, 4⟩) 8 = true := by decide +kernel
example : imported "type as as Y" "type_alias" true (some ⟨5, 7⟩) 11 = true := by decide +kernel
example : imported "type X as Y" "type_alias" true (some ⟨5, 6⟩) 10 = true := by decide +kernel
example : imported "#x as #y" "alias" false (some ⟨0, 2⟩) 6 = true := by decide +kernel
example : imported "ty\\u0070e \\u0061s X" "alias" false (some ⟨0, 9⟩) 18 = true := by decide +kernel

example : (match parse .named_imports "{'a' as b, default as d,}" with
    | .hit (.mk _ .namedImports (.many xs .nil) _) 25 tr =>
      xs.span == ⟨1, 24⟩ && xs.trailingComma &&
      (xs.values.flatMap Node.children).map Node.kind ==
        [.stringLiteral, .identifier, .identifier, .identifier] &&
      tr.marks.filter (fun m => m.rule == .import_specifier) ==
        [⟨.import_specifier, "alias", 1, 9⟩, ⟨.import_specifier, "alias", 10, 23⟩]
    | _ => false) = true := by decide +kernel

example : (match parse .export_specifier "type as as 'x'" with
    | .hit (.mk _ .exportSpecifier (.flag true (.optional (some prop) (.child name .nil))) _) 14 tr =>
      prop.span == ⟨5, 7⟩ && name.kind == .stringLiteral && name.span == ⟨11, 14⟩ &&
      tr.tokens.map Token.kind == [.kwType, .kwAs, .kwAs, .stringLiteral]
    | _ => false) = true := by decide +kernel

example : (match parse .named_exports "{'x', type as,}" with
    | .hit n 15 tr =>
      n.preorder.map Node.kind == [.namedExports, .exportSpecifier, .stringLiteral,
        .exportSpecifier, .identifier] &&
      tr.marks.contains ⟨.export_specifier, "type", 5, 13⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_specifier "default", parse .import_specifier "x as 'y'",
    parse .import_specifier "type X as class", parse .export_specifier "x \\u0061s y" with
    | .fail (.syntaxError 0), .fail (.syntaxError 5), .fail (.syntaxError 10), .fail (.syntaxError 2) => true
    | _, _, _, _ => false) = true := by decide +kernel

example : (match parse .named_imports "{x", parse .named_exports "{x as }",
    parse .named_imports "{from 'x'}" with
    | .fail (.syntaxError 2), .fail (.syntaxError 6), .fail (.syntaxError 1) => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.SpecifierExamples
