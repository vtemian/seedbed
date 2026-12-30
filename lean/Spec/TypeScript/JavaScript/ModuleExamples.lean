import Spec.TypeScript.JavaScript.ModuleSyntax

namespace Spec.TypeScript.JavaScript.ModuleExamples

inductive Outcome where
  | error (why : Initial.Failure)
  | ok (stop : Nat)
  | violation (rule : Rule) (label : String) (span : Span) (priority : Nat)
  deriving DecidableEq

def shape : CheckedReply → Outcome
  | .fail why => .error why
  | .hit _ stop _ => .ok stop
  | .violation i => .violation i.rule i.alternative.val i.span i.priority

def read (s : String) (kind : FileKind := .js) : Outcome :=
  shape (ModuleSyntax.read (Spec.Lexical.utf8_text s) kind .module 128)

theorem import_type : read "import type X from 'm'" =
    .violation .import_clause "type" ⟨0, 22⟩ 352 := by decide +kernel
example : read "import type {X} from 'm';" .jsx =
    .violation .import_clause "type" ⟨0, 25⟩ 352 := by decide +kernel
example : read "import type * as X from 'm'" =
    .violation .import_clause "type" ⟨0, 27⟩ 352 := by decide +kernel
example : read "import type from from 'm'" =
    .violation .import_clause "type" ⟨0, 25⟩ 352 := by decide +kernel
example : read "export type * from 'm'" =
    .violation .export_declaration "star" ⟨0, 22⟩ 353 := by decide +kernel
example : read "export type {x}" =
    .violation .export_declaration "named" ⟨0, 15⟩ 354 := by decide +kernel
example : read "export type * as X from 'm'" .mjs =
    .violation .export_declaration "namespace" ⟨0, 27⟩ 355 := by decide +kernel
example : read "import {type X} from 'm'" =
    .violation .import_specifier "type" ⟨8, 14⟩ 356 := by decide +kernel
example : read "import {type as as X} from 'm'" =
    .violation .import_specifier "type_alias" ⟨8, 20⟩ 357 := by decide +kernel
example : read "export {type x}" =
    .violation .export_specifier "type" ⟨8, 14⟩ 358 := by decide +kernel
example : read "π;export {x,type Ω as y}" .jsx =
    .violation .export_specifier "type_alias" ⟨13, 25⟩ 359 := by decide +kernel

example : read "import type from 'm'" = .ok 20 := by decide +kernel
example : read "import type, {x} from 'm'" .jsx = .ok 25 := by decide +kernel
example : read "import {type} from 'm'" = .ok 22 := by decide +kernel
example : read "import {type as X} from 'm'" = .ok 27 := by decide +kernel
example : read "export {type as X, X as type}" = .ok 29 := by decide +kernel
example : read "export * as type from 'm'" = .ok 25 := by decide +kernel

example : read "export type {type x}" =
    .violation .export_declaration "named" ⟨0, 20⟩ 354 := by decide +kernel
example : read "import {type X} from 'm'; export type {Y}" =
    .violation .import_specifier "type" ⟨8, 14⟩ 356 := by decide +kernel
example : read "import type X from 'm';}" = .error (.syntaxError 23) := by decide +kernel

private def typed (s : String) (kind : TypeScript.FileKind) : Bool :=
  match Full.parseChecked (Spec.Lexical.utf8_text s) kind with
  | .ok _ => true
  | .error _ => false

example : typed "import type X from 'm'" .ts = true := by decide +kernel
example : typed "import type X from 'm'" .tsx = true := by decide +kernel
example : typed "export {type x as y} from 'm'" .tsx = true := by decide +kernel

end Spec.TypeScript.JavaScript.ModuleExamples
