import Spec.TypeScript.Lexical.TemplateStepFinish
import Spec.TypeScript.Lexical.TemplateStepValid

namespace Spec.TypeScript

structure TemplateLiteral where
  span : Span
  continuation : Bool
  delimiter : TemplateDelimiter
  characters : List TemplateUnit
  deriving DecidableEq, Repr

def TemplateLiteral.value (src : Source) (t : TemplateLiteral) : List Nat :=
  t.characters.flatMap (TemplateUnit.units src)

def TemplateUnit.issue : TemplateUnit → Option Diagnostic
  | .decoded _ => none
  | .invalid _ d => some d

def templateStart (src : Source) (pos : Nat) (continuation : Bool) : Option Nat :=
  matchBytes src pos [if continuation then 125 else 96]

def templateRun (src : Source) (pos : Nat) (permissive : Bool) :
    Except Diagnostic (List TemplateUnit × TemplateDelimiter × Nat) :=
  match _h : templateStep src pos permissive with
  | .error d => .error d
  | .ok (.finish delimiter stop) => .ok ([], delimiter, stop)
  | .ok (.unit u) =>
    match templateRun src u.next permissive with
    | .error d => .error d
    | .ok (us, delimiter, stop) => .ok (u :: us, delimiter, stop)
termination_by src.length - pos
decreasing_by
  obtain ⟨hl, hh, _⟩ := templateStep_valid _h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

abbrev TemplateLiteralResult := Except Diagnostic (Option TemplateLiteral)

def templateLiteral (src : Source) (pos : Nat) (continuation tagged : Bool) : TemplateLiteralResult :=
  match templateStart src pos continuation with
  | none => .ok none
  | some start =>
    match templateRun src start (!continuation || tagged) with
    | .error d => .error d
    | .ok (us, delimiter, stop) =>
      match if tagged then none else us.findSome? TemplateUnit.issue with
      | some d => .error d
      | none => .ok (some ⟨⟨pos, stop⟩, continuation, delimiter, us⟩)

inductive TemplateSteps (src : Source) (permissive : Bool) : Nat → Nat → List TemplateUnit → Prop
  | nil {pos} : TemplateSteps src permissive pos pos []
  | cons {pos stop u us} : templateStep src pos permissive = .ok (.unit u) →
      TemplateSteps src permissive u.next stop us → TemplateSteps src permissive pos stop (u :: us)

end Spec.TypeScript
