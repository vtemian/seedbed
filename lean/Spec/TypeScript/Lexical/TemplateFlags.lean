import Spec.TypeScript.Lexical.TemplateLiteralValid
import Spec.TypeScript.Lexical.StringFlags

namespace Spec.TypeScript

structure TemplateFlags where
  escapes : StringFlags
  issue : Option Diagnostic
  deriving DecidableEq, Repr

def TemplateFlags.plain : TemplateFlags := ⟨.plain, none⟩

def TemplateFlags.add (acc : TemplateFlags) (u : TemplateUnit) : TemplateFlags :=
  match u with
  | .decoded s => ⟨acc.escapes.add s, acc.issue⟩
  | .invalid _ d => ⟨acc.escapes, acc.issue.or (some d)⟩

private def decodedAs (kind : StringUnitKind) : TemplateUnit → Bool
  | .decoded s => s.kind == kind
  | .invalid _ _ => false

def TemplateLiteral.flags (t : TemplateLiteral) : TemplateFlags :=
  ⟨⟨t.characters.any (decodedAs .fixed), t.characters.any (decodedAs .braced),
    t.characters.any (decodedAs .hex)⟩, t.characters.findSome? TemplateUnit.issue⟩

theorem TemplateFlags.fold (us : List TemplateUnit) (acc : TemplateFlags) :
    us.foldl add acc = ⟨⟨acc.escapes.fixed || us.any (decodedAs .fixed),
      acc.escapes.braced || us.any (decodedAs .braced),
      acc.escapes.hex || us.any (decodedAs .hex)⟩,
      acc.issue.or (us.findSome? TemplateUnit.issue)⟩ := by
  induction us generalizing acc with
  | nil => simp
  | cons u us ih =>
    cases u <;> simp [ih, add, StringFlags.add, decodedAs, Bool.or_assoc,
      List.findSome?, TemplateUnit.issue]

theorem TemplateLiteral.fold_flags (t : TemplateLiteral) :
    t.characters.foldl TemplateFlags.add .plain = t.flags := by
  simp [TemplateFlags.fold, TemplateFlags.plain, StringFlags.plain, flags]

theorem templateLiteral_no_issue {src : Source} {pos : Nat} {continuation : Bool} {t : TemplateLiteral}
    (h : templateLiteral src pos continuation false = .ok (some t)) : t.flags.issue = none :=
  (templateLiteral_some.mp h).2.2.2.2.resolve_left (by decide)

private def flagsOf (text : String) :=
  (templateLiteral (Lexical.utf8_text text) 0 false true).toOption.join.map TemplateLiteral.flags

example : flagsOf "`a\\n\\q\\\r\n`" = some .plain := by decide +kernel
example : flagsOf "`\\x41\\u0042\\u{43}`" = some ⟨⟨true, true, true⟩, none⟩ := by decide +kernel
example : flagsOf "`\\8\\u0042\\xg\\u{43}`" =
    some ⟨⟨true, true, false⟩, some ⟨.nonOctalDecimalEscape, 1⟩⟩ := by decide +kernel
example : flagsOf "`\\x41\\u{}${x}" =
    some ⟨⟨false, false, true⟩, some ⟨.hexDigitExpected, 8⟩⟩ := by decide +kernel

end Spec.TypeScript
