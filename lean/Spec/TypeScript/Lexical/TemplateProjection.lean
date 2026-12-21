import Spec.TypeScript.Lexical.TemplateFlags
import Spec.TypeScript.Lexical.TemplateReplay

namespace Spec.TypeScript

def replayTemplateLiteral (src : Source) (span : Span) : Option TemplateLiteral :=
  match templateLiteral src span.start (src[span.start]? == some 125) true with
  | .ok (some t) => if t.span = span then some t else none
  | _ => none

def templateFlags (t : TemplateLiteral) : Nat :=
  let f := t.flags
  (if f.escapes.braced then 8 else 0) + (if f.escapes.fixed then 1024 else 0) +
    (if f.issue.isSome then 2048 else 0) + (if f.escapes.hex then 4096 else 0)

variable {src : Source} {span : Span} {pos : Nat} {t : TemplateLiteral}

theorem replayTemplateLiteral_iff :
    replayTemplateLiteral src span = some t ↔
      templateLiteral src span.start (src[span.start]? == some 125) true = .ok (some t) ∧
      t.span = span := by
  unfold replayTemplateLiteral
  cases templateLiteral src span.start (src[span.start]? == some 125) true with
  | error => simp
  | ok r =>
    cases r with
    | none => simp
    | some u => split <;> simp_all <;> grind

theorem TemplateSteps.permissive {stop : Nat} {us : List TemplateUnit} {mode : Bool}
    (h : TemplateSteps src mode pos stop us) : TemplateSteps src true pos stop us := by
  induction h with
  | nil => exact .nil
  | cons hu _ ih => exact .cons (templateStep_permissive hu) ih

theorem replayTemplateLiteral_of_scan {continuation tagged : Bool}
    (h : templateLiteral src pos continuation tagged = .ok (some t)) :
    replayTemplateLiteral src t.span = some t := by
  obtain ⟨hp, hc, hs, hr, _⟩ := templateLiteral_some.mp h
  have ho : (src[pos]? == some 125) = continuation := by
    unfold templateStart at hs
    rw [matchBytes] at hs
    obtain ⟨step, hb, hm⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨byte, hb, rfl⟩ := Option.map_eq_some_iff.mp hb
    cases continuation <;> simp at hm ⊢ <;> grind
  rw [replayTemplateLiteral_iff, hp, ho, templateLiteral_some, Bool.or_true]
  obtain ⟨last, steps, hd⟩ := templateRun_ok.mp hr
  exact ⟨⟨hp, hc, hs, templateRun_ok.mpr ⟨last, steps.permissive, hd⟩, .inl rfl⟩, rfl⟩

theorem replayTemplateLiteral_value (h : replayTemplateLiteral src span = some t) :
    replayTemplate src t.body.start t.body.stop = some (t.value src) :=
  templateLiteral_replay (replayTemplateLiteral_iff.mp h).1

private def project (text : String) (span : Span) :=
  let src := Lexical.utf8_text text
  (replayTemplateLiteral src span).map fun t => (t.body.bytes src, t.value src, templateFlags t)

example : project " `a\r\nb`;" ⟨1, 7⟩ = some ([97, 13, 10, 98], [97, 10, 98], 0) := by
  decide +kernel
example : project "`\\u{1F350}`" ⟨0, 11⟩ =
    some (Lexical.utf8_text "\\u{1F350}", [0xD83C, 0xDF50], 8) := by decide +kernel
example : project "`\\x41${x}" ⟨0, 7⟩ =
    some (Lexical.utf8_text "\\x41", [65], 4096) := by decide +kernel
example : project "}\\8${x}" ⟨0, 5⟩ = some ([92, 56], [92, 56], 2048) := by decide +kernel
example : project "}\\uD800`" ⟨0, 8⟩ =
    some (Lexical.utf8_text "\\uD800", [0xD800], 1024) := by decide +kernel
example : project "`\\x41\\8\\u0042\\u{43}`" ⟨0, 20⟩ =
    some (Lexical.utf8_text "\\x41\\8\\u0042\\u{43}", [65, 92, 56, 66, 67], 7176) := by decide +kernel
example : project "`x`;" ⟨0, 2⟩ = none := by decide +kernel
example : project "`x`;" ⟨0, 4⟩ = none := by decide +kernel
example : project "'x`" ⟨0, 3⟩ = none := by decide +kernel

end Spec.TypeScript
