import Spec.TypeScript.Full.SourceFile

namespace Spec.TypeScript.Full.SourceFileExamples

private def parse (text : String) := parseFile (Initial.ascii text) .ts

example : (match parse "/// <reference />\n)" with
    | .error (.inl (.syntaxError 18)) => true
    | _ => false) = true := by decide +kernel

example : (match parse "/// <reference />\nx;" with
    | .error (.inr (.invalidReference ⟨0, 17⟩)) => true
    | _ => false) = true := by decide +kernel

example : (match parse "/// <amd-module name='a'/>\n/// <amd-module name='b'/>" with
    | .error (.inr (.duplicateModule ⟨27, 53⟩)) => true
    | _ => false) = true := by decide +kernel

example : (match parse "await(x);" with
    | .ok f => f.indicator.isNone && f.statements.map (·.flags.awaitContext) == [false]
    | _ => false) = true := by decide +kernel

example : (match parse "await(x);export {};" with
    | .ok f => f.indicator.isSome && f.statements.map (·.flags.awaitContext) == [true, false]
    | _ => false) = true := by decide +kernel

example : (match parse "await /import.meta/ + x; await(y);" with
    | .ok f =>
      needsReparse f.first && f.indicator.isNone && f.tree.flags.possiblyContainsImportMeta &&
      f.statements.map (·.flags.awaitContext) == [true, true] &&
      f.trace.tokens.any (·.kind == .regex) && !f.trace.tokens.any (·.kind == .kwImport)
    | _ => false) = true := by decide +kernel

example : (match parse "x; /*a*/\n" with
    | .ok f =>
      f.tree.span == ⟨0, 9⟩ && f.eof.span == ⟨9, 9⟩ && f.selected.stop == 2 &&
      f.trace.tokens.map Token.kind == [.identifier, .semicolon, .eof] &&
      f.selected.eof.spans == [⟨2, 3⟩, ⟨3, 8⟩, ⟨8, 9⟩, ⟨9, 9⟩] &&
      rebuild (Initial.ascii "x; /*a*/\n") f.trace.tokens == Initial.ascii "x; /*a*/\n"
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.SourceFileExamples
