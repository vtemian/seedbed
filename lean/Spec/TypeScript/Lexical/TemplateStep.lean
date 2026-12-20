import Spec.TypeScript.Lexical.TemplateValidity

namespace Spec.TypeScript

inductive TemplateDelimiter where
  | backtick | substitution
  deriving DecidableEq, Repr

def TemplateDelimiter.bytes : TemplateDelimiter → Source
  | .backtick => [96]
  | .substitution => [36, 123]

inductive TemplateStep where
  | finish (delimiter : TemplateDelimiter) (stop : Nat)
  | unit (u : TemplateUnit)
  deriving DecidableEq, Repr

abbrev TemplateStepResult := Except Diagnostic TemplateStep

def rawTemplateCharacter (src : Source) (pos : Nat) : TemplateStepResult :=
  match sourceCharacter src pos with
  | .error d => .error d
  | .eof => .error ⟨.unterminatedTemplate, pos⟩
  | .scalar value next =>
    if value = 13 then
      let stop := (matchBytes src next [10]).getD next
      .ok (.unit (.decoded ⟨some 10, stop, .raw⟩))
    else .ok (.unit (.decoded ⟨some value, next, .raw⟩))

def templateStep (src : Source) (pos : Nat) (tagged : Bool) : TemplateStepResult :=
  match matchBytes src pos [96] with
  | some stop => .ok (.finish .backtick stop)
  | none =>
    match matchBytes src pos [36, 123] with
    | some stop => .ok (.finish .substitution stop)
    | none =>
      match templateEscape src pos tagged with
      | .error d => .error d
      | .ok (some u) => .ok (.unit u)
      | .ok none => rawTemplateCharacter src pos

end Spec.TypeScript
