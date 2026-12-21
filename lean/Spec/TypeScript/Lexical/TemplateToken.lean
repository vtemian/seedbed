import Spec.TypeScript.Lexical.NameToken
import Spec.TypeScript.Lexical.TemplateFlags

namespace Spec.TypeScript.Initial

def templateLead (byte : Nat) (goal : Goal) : Bool :=
  byte == 96 || (byte == 125 && (goal == .templateContinuation || goal == .taggedTemplateContinuation))

def templateTagged (continuation : Bool) (goal : Goal) : Bool :=
  if continuation then goal == .taggedTemplateContinuation else goal != .templateStart

def templateKind (continuation : Bool) (delimiter : TemplateDelimiter) : TokenKind :=
  match continuation, delimiter with
  | false, .backtick => .noSubstitutionTemplateLiteral
  | false, .substitution => .templateHead
  | true, .substitution => .templateMiddle
  | true, .backtick => .templateTail

def templateLexeme (src : Source) (pos : Nat) (continuation : Bool) (goal : Goal) : FlaggedLexeme :=
  match templateLiteral src pos continuation (templateTagged continuation goal) with
  | .error d => .error d
  | .ok none => .error ⟨.unexpectedByte, pos⟩
  | .ok (some t) =>
    .ok (templateKind t.continuation t.delimiter, t.span.stop,
      ⟨t.flags.escapes.fixed, t.flags.escapes.braced⟩)

variable {src : Source} {pos stop : Nat} {continuation : Bool} {goal : Goal}
  {kind : TokenKind} {flags : TokenFlags} {d : Diagnostic}

theorem templateLexeme_ok : templateLexeme src pos continuation goal = .ok (kind, stop, flags) ↔
    ∃ t, templateLiteral src pos continuation (templateTagged continuation goal) = .ok (some t) ∧
      kind = templateKind t.continuation t.delimiter ∧ stop = t.span.stop ∧
      flags = ⟨t.flags.escapes.fixed, t.flags.escapes.braced⟩ := by
  unfold templateLexeme
  split <;> simp_all <;> simp [eq_comm]

theorem templateLexeme_valid (h : templateLexeme src pos continuation goal = .ok (kind, stop, flags)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  obtain ⟨t, ht, rfl, rfl, _⟩ := templateLexeme_ok.mp h
  obtain ⟨_, hl, hh, _⟩ := templateLiteral_valid ht
  exact ⟨by cases t.continuation <;> cases t.delimiter <;> decide, by grind, hh⟩

theorem templateLexeme_error_of_lead {first : ByteStep} (hb : readByte src pos = some first)
    (hl : templateLead first.value goal = true) :
    templateLexeme src pos (first.value == 125) goal = .error d ↔
      templateLiteral src pos (first.value == 125) (templateTagged (first.value == 125) goal) =
        .error d := by
  unfold templateLexeme
  split
  · simp_all
  next hn =>
    rw [templateLiteral_none, templateStart] at hn
    simp [templateLead] at hl
    rcases hl with h | ⟨h, _⟩ <;> simp [matchBytes, hb, h] at hn
  · simp_all

private def probe (s : String) (continuation : Bool) (goal : Goal) : FlaggedLexeme :=
  templateLexeme (Lexical.utf8_text s) 0 continuation goal

example : probe "`\\8`" false .normal = .ok (.noSubstitutionTemplateLiteral, 4, .plain) := by
  cbv
example : probe "`\\8`" false .templateStart = .error ⟨.nonOctalDecimalEscape, 1⟩ := by cbv
example : probe "`\\u0041${" false .templateStart = .ok (.templateHead, 9, ⟨true, false⟩) := by
  cbv
example : probe "}${" true .templateContinuation = .ok (.templateMiddle, 3, .plain) := by cbv
example : probe "}\\u{61}`" true .templateContinuation = .ok (.templateTail, 8, ⟨false, true⟩) := by
  cbv
example : probe "}\\8`" true .templateContinuation = .error ⟨.nonOctalDecimalEscape, 1⟩ := by
  cbv
example : probe "}\\8`" true .taggedTemplateContinuation = .ok (.templateTail, 4, .plain) := by
  cbv

end Spec.TypeScript.Initial
