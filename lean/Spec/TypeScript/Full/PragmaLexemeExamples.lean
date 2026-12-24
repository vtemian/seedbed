import Spec.Lexical.SourceCharacter
import Spec.TypeScript.Full.PragmaLexeme

namespace Spec.TypeScript.Full.PragmaLexemeExamples

open Spec.Lexical (utf8_text)

private def name (text : String) : Option PragmaName :=
  let src := utf8_text text
  pragmaName src ⟨.lineComment, ⟨0, src.length⟩⟩

private def path (text : String) : Option Span :=
  let src := utf8_text text
  pragmaArgument src ⟨.lineComment, ⟨0, src.length⟩⟩ "path"

example : name "///<ReFeReNcE /> tail" = some .reference := by decide +kernel
example : name "///\t<AMD-Module name='x'/>" = some .amdModule := by decide +kernel
example : name "/// <amd-dependency path=\"a\"/>" = some .amdDependency := by decide +kernel

example : ["// <reference />", "//// <reference />", "/// <reference/>",
    "/// <reference path='x'>", "/// <reference\u200b/>", "/// <unknown />"].all
    (fun s => (name s).isNone) = true := by decide +kernel

example : path "/// <reference path=''/>" = some ⟨21, 21⟩ := by decide +kernel
example : path "/// <reference path=\"\"/>" = some ⟨21, 21⟩ := by decide +kernel
example : path "/// <reference \u200bpath='x'/>" = none := by decide +kernel
example : path "/// <reference xpath='x'/>" = none := by decide +kernel
example : path "/// <reference path=x/>" = none := by decide +kernel

private def sample := utf8_text "  /// <reference\tTyPeS = '🍐π' types='last'/>"

example : pragmaArgument sample ⟨.lineComment, ⟨2, sample.length⟩⟩ "types" =
    some ⟨26, 32⟩ := by decide +kernel

example : (Span.mk 26 32).bytes sample = utf8_text "🍐π" := by decide +kernel

example : pragmaArgument sample ⟨.lineComment, ⟨2, 32⟩⟩ "types" = none := by decide +kernel

end Spec.TypeScript.Full.PragmaLexemeExamples
