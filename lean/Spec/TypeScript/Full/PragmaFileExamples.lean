import Spec.TypeScript.Full.PragmaFile
import Spec.Lexical.SourceCharacter

namespace Spec.TypeScript.Full.PragmaFileExamples

open Spec.Lexical (utf8_text)

private def first : Pragma := .amd ⟨0, 26⟩ (.moduleName ⟨22, 23⟩)
private def emptyName : Pragma := .amd ⟨27, 52⟩ (.moduleName ⟨49, 49⟩)
private def last : Pragma := .amd ⟨53, 79⟩ (.moduleName ⟨75, 76⟩)

example : pragmaIssues [first, emptyName, last] =
    [.duplicateModule ⟨27, 52⟩] := by decide +kernel

example : pragmaIssues [emptyName, last] = [] := by decide +kernel

example : pragmaIssues [first, .amd ⟨27, 52⟩ (.dependency ⟨49, 49⟩ none), last] =
    [.duplicateModule ⟨53, 79⟩] := by decide +kernel

example : pragmaIssues [
    first, .reference ⟨27, 44⟩ .invalid, last,
    .reference ⟨80, 130⟩ (.types ⟨102, 105⟩ .invalid false),
    .amd ⟨131, 157⟩ (.moduleName ⟨153, 154⟩)] =
    [.duplicateModule ⟨53, 79⟩, .duplicateModule ⟨131, 157⟩,
     .invalidReference ⟨27, 44⟩, .invalidMode ⟨102, 105⟩] := by decide +kernel

example : pragmaIssues [
    .reference ⟨0, 26⟩ .noDefaultLib, emptyName, last,
    .amd ⟨80, 106⟩ (.moduleName ⟨102, 103⟩),
    .reference ⟨107, 157⟩ (.types ⟨129, 130⟩ .invalid true),
    .reference ⟨158, 175⟩ .invalid] =
    [.invalidMode ⟨129, 130⟩, .invalidReference ⟨158, 175⟩,
     .duplicateModule ⟨80, 106⟩] := by decide +kernel

example : filePragmas (utf8_text "  /// <reference />\nlet a;\n/// <reference />") =
    [.reference ⟨2, 19⟩ .invalid] := by with_unfolding_all rfl

example : filePragmas (utf8_text "/// <reference />\n/// <amd-module name=\"a\"/>") =
    [.reference ⟨0, 17⟩ .invalid, .amd ⟨18, 44⟩ (.moduleName ⟨40, 41⟩)] := by
  with_unfolding_all rfl

end Spec.TypeScript.Full.PragmaFileExamples
