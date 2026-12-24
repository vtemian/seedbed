import Spec.TypeScript.Full.Pragma
import Spec.Lexical.SourceCharacter

namespace Spec.TypeScript.Full.PragmaExamples

open Spec.Lexical (utf8_text)

private def reference (args : String) : ReferenceDirective :=
  let src := utf8_text ("/// <reference " ++ args ++ "/>")
  referenceDirective src ⟨.lineComment, ⟨0, src.length⟩⟩

private def amd (name : PragmaName) (text : String) : Option AmdDirective :=
  let src := utf8_text text
  amdDirective src ⟨.lineComment, ⟨0, src.length⟩⟩ name

example : reference "bad='bad'" = .invalid := by decide +kernel
example : reference "no-default-lib='True'" = .invalid := by decide +kernel

example : reference "types='x' resolution-mode='bad' no-default-lib='true'" =
    .noDefaultLib := by decide +kernel

example : reference "types='a' lib='b' path='c'" =
    .types ⟨22, 23⟩ .absent false := by decide +kernel

example : reference "lib='b' path='c' types='a'" =
    .types ⟨39, 40⟩ .absent false := by decide +kernel

example : reference "types='🍐' resolution-mode='import' preserve='true'" =
    .types ⟨22, 26⟩ .importMode true := by decide +kernel

example : reference "types='a' resolution-mode=\"require\" preserve='True'" =
    .types ⟨22, 23⟩ .requireMode false := by decide +kernel

example : reference "types='a' resolution-mode='IMPORT'" =
    .types ⟨22, 23⟩ .invalid false := by decide +kernel

example : reference "types='a' resolution-mode=\"\"" =
    .types ⟨22, 23⟩ .absent false := by decide +kernel

example : reference "path='a' lib='b' resolution-mode='bad' preserve='true'" =
    .lib ⟨29, 30⟩ true := by decide +kernel

example : reference "path='a' no-default-lib='false'" =
    .path ⟨21, 22⟩ false := by decide +kernel

example : reference "path='π' preserve='true'" = .path ⟨21, 23⟩ true := by decide +kernel

example : amd .amdModule "/// <amd-module path='a'/>" = none := by decide +kernel

example : amd .amdModule "/// <amd-module name='pkg'/>" =
    some (.moduleName ⟨22, 25⟩) := by decide +kernel

example : amd .amdModule "/// <amd-module name=\"\"/>" =
    some (.moduleName ⟨22, 22⟩) := by decide +kernel

example : amd .amdDependency "/// <amd-dependency name='n'/>" = none := by decide +kernel

example : amd .amdDependency "/// <amd-dependency path='x'/>" =
    some (.dependency ⟨26, 27⟩ none) := by decide +kernel

example : amd .amdDependency "/// <amd-dependency path='x' name='n'/>" =
    some (.dependency ⟨26, 27⟩ (some ⟨35, 36⟩)) := by decide +kernel

end Spec.TypeScript.Full.PragmaExamples
