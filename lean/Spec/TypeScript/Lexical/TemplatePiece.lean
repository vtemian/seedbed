import Spec.TypeScript.Lexical.TemplateFlags

namespace Spec.TypeScript

def templatePiece (src : Source) (pos : Nat) (continuation tagged : Bool)
    (delimiter : TemplateDelimiter) : TemplateLiteralResult :=
  (templateLiteral src pos continuation tagged).map
    (Option.filter fun t => t.delimiter == delimiter)

def noSubstitutionTemplate (src : Source) (pos : Nat) (tagged : Bool) : TemplateLiteralResult :=
  templatePiece src pos false tagged .backtick

def templateHead (src : Source) (pos : Nat) (tagged : Bool) : TemplateLiteralResult :=
  templatePiece src pos false tagged .substitution

def templateMiddle (src : Source) (pos : Nat) (tagged : Bool) : TemplateLiteralResult :=
  templatePiece src pos true tagged .substitution

def templateTail (src : Source) (pos : Nat) (tagged : Bool) : TemplateLiteralResult :=
  templatePiece src pos true tagged .backtick

variable {src : Source} {pos : Nat} {continuation tagged : Bool} {delimiter : TemplateDelimiter}

theorem templatePiece_some {t : TemplateLiteral} :
    templatePiece src pos continuation tagged delimiter = .ok (some t) ↔
      templateLiteral src pos continuation tagged = .ok (some t) ∧ t.delimiter = delimiter := by
  unfold templatePiece
  cases templateLiteral src pos continuation tagged with
  | error => simp [Except.map]
  | ok opt => simp [Except.map, Option.filter_eq_some_iff]

theorem templatePiece_none :
    templatePiece src pos continuation tagged delimiter = .ok none ↔
      templateStart src pos continuation = none ∨
      ∃ t, templateLiteral src pos continuation tagged = .ok (some t) ∧ t.delimiter ≠ delimiter := by
  rw [← templateLiteral_none, templatePiece]
  cases templateLiteral src pos continuation tagged with
  | error => simp [Except.map]
  | ok opt => cases opt <;> simp [Except.map, Option.filter]

theorem templatePiece_error {d : Diagnostic} :
    templatePiece src pos continuation tagged delimiter = .error d ↔
      templateLiteral src pos continuation tagged = .error d := by
  unfold templatePiece
  cases templateLiteral src pos continuation tagged <;> simp [Except.map]

end Spec.TypeScript
