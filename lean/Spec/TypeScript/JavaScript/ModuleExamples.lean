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

def importSource := Spec.Lexical.utf8_text "import type X from 'm'"

private def withinLimit : Initial.Reply File → Bool
  | .fail _ => false
  | .hit f _ _ => ((tree importSource f).visits []).all fun v => v.path.length ≤ 3

private theorem violation {reply : CheckedReply}
    (h : shape reply = .violation .import_clause "type" ⟨0, 22⟩ 352) :
    ∃ i, reply = .violation i ∧ i.span = ⟨0, 22⟩ ∧ i.priority = 352 := by
  cases reply with
  | hit | fail => cases h
  | violation i =>
    obtain ⟨_, _, span, priority⟩ := Outcome.violation.inj h
    exact ⟨i, rfl, span, priority⟩

theorem import_result :
    ∃ f stop tr i, parse importSource .js .module 128 = .hit f stop tr ∧
      ModuleSyntax.read importSource .js .module 128 = .violation i ∧
      i.span = ⟨0, 22⟩ ∧ i.priority = 352 ∧
      ∀ v ∈ (tree importSource f).visits [], v.path.length ≤ 3 := by
  have fits : withinLimit (parse importSource .js .module 128) = true := by decide +kernel
  obtain ⟨i, later, span, priority⟩ := violation import_type
  have raw : ModuleSyntax.read importSource .js .module 128 = .violation i := later
  rw [ModuleSyntax.read, checked_violation] at raw
  obtain ⟨f, stop, tr, hit, _⟩ := raw
  rw [hit, withinLimit, List.all_eq_true] at fits
  exact ⟨f, stop, tr, i, hit, later, span, priority, fun v h => of_decide_eq_true (fits v h)⟩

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
