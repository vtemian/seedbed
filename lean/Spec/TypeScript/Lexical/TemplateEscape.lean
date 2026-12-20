import Spec.TypeScript.Lexical.StringCharacterValid
import Spec.TypeScript.Lexical.TemplateInvalid

namespace Spec.TypeScript

inductive TemplateUnit where
  | decoded (u : StringUnit)
  | invalid (span : Span) (issue : Diagnostic)
  deriving DecidableEq, Repr

def TemplateUnit.next : TemplateUnit → Nat
  | .decoded u => u.next
  | .invalid span _ => span.stop

def TemplateUnit.units (src : Source) : TemplateUnit → List Nat
  | .decoded u => u.units
  | .invalid span _ => span.bytes src

abbrev TemplateUnitResult := Except Diagnostic (Option TemplateUnit)

def templateEscape (src : Source) (pos : Nat) (tagged : Bool) : TemplateUnitResult :=
  match escapeSequence src pos with
  | .ok u => .ok (u.map TemplateUnit.decoded)
  | .error d =>
    if tagged then
      match invalidTemplateEnd src pos with
      | some stop => .ok (some (.invalid ⟨pos, stop⟩ d))
      | none => .error d
    else .error d

end Spec.TypeScript
