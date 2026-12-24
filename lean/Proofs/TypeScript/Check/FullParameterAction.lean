import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullChoiceParameterCheckMarks
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.parameter_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

abbrev Found := Reports Full.ChoiceParameterCheck.group

inductive Aligned : Action → Full.Signatures.Action → Prop
  | stop {r xs} (good : Found r xs) : Aligned (.Stop r) (.stop xs)
  | more (b : Bool) : Aligned (.More b) (.more b)

structure ListRel (m : ListMeta) (xs : Initial.Items Full.Node) : Prop where
  span : specSpan m.span = xs.span
  count : m.count.val = xs.values.length
  comma : m.trailing_comma = xs.trailingComma

variable {src : Source} {x : SourceFile} {p : Handle} {n : Full.Node}
  {m : ListMeta} {xs : Initial.Items Full.Node}

private theorem trailing_spec (ok : ListRel m xs) :
    trailing m ⦃ r => Found (some r)
      (some (⟨"rest_comma", by decide⟩, ⟨xs.span.stop - 1, xs.span.stop⟩)) ⦄ := by
  have stop : m.span.stop.val = xs.span.stop := congrArg Span.stop ok.span
  rw [trailing]
  split
  · rw [Std.bind_ok]
    apply marks.emit_rest_comma_spec
    simp only [specSpan, Span.mk.injEq]
    scalar_tac
  · step
    apply marks.emit_rest_comma_spec
    simp only [specSpan, Span.mk.injEq]
    scalar_tac

private theorem rest_spec (all : Complete src x) (present : At src x p n)
    (ok : ListRel m xs) (tail : Tail) (dots key : Full.Node)
    (dotsEq : specSpan tail.dots = dots.span) (keyEq : specSpan tail.key = key.span) :
    rest x p m tail ⦃ r => Found r (Full.Signatures.rest xs n dots key tail.later) ⦄ := by
  rw [rest, Full.Signatures.rest]
  cases tail.later with
  | true =>
    apply WP.spec_bind (marks.emit_rest_last_spec _ _ dotsEq)
    intro _ rel
    exact (WP.spec_ok _).mpr rel
  | false =>
    apply WP.spec_bind (roles.read_spec (key := 5#usize) (role := "questionToken") all present rfl)
    intro q viewed
    generalize n.atRole "questionToken" = opt at viewed ⊢
    cases viewed with
    | some hdr =>
      apply WP.spec_bind (marks.emit_rest_optional_spec _ _ hdr.span)
      intro _ rel
      exact (WP.spec_ok _).mpr rel
    | none =>
      apply WP.spec_bind (has_spec (key := 7#usize) (role := "initializer") all present rfl)
      rintro _ rfl
      cases n.hasRole "initializer" with
      | true =>
        apply WP.spec_bind (marks.emit_rest_initializer_spec _ _ keyEq)
        intro _ rel
        exact (WP.spec_ok _).mpr rel
      | false =>
        rw [← ok.comma]
        cases m.trailing_comma with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          apply WP.spec_bind (all.header present)
          rintro _ ⟨info, rfl, hdr⟩
          simp only [ambient_eq hdr]
          cases n.flags.ambient with
          | true => exact (WP.spec_ok _).mpr .none
          | false =>
            apply WP.spec_bind (trailing_spec ok)
            intro hit found
            exact (WP.spec_ok _).mpr found

private theorem ordinary_spec (all : Complete src x) (present : At src x p n)
    (key : Full.Node) (span : text.Span) (he : specSpan span = key.span) (seen : Bool) :
    ordinary x p span seen ⦃ r => Aligned r (Full.Signatures.ordinary n key seen) ⦄ := by
  rw [ordinary, Full.Signatures.ordinary]
  apply WP.spec_bind (has_spec (key := 5#usize) (role := "questionToken") all present rfl)
  rintro _ rfl
  apply WP.spec_bind (has_spec (key := 7#usize) (role := "initializer") all present rfl)
  rintro _ rfl
  change _ ⦃ r => Aligned r
    (if n.hasRole "questionToken" && n.hasRole "initializer" then
      .stop (some (⟨"optional_initializer", by decide⟩, key.span))
    else if seen && !n.hasRole "questionToken" && !n.hasRole "initializer" then
      .stop (some (⟨"required_after_optional", by decide⟩, key.span))
    else .more (seen || n.hasRole "questionToken")) ⦄
  cases seen <;> cases n.hasRole "questionToken" <;> cases n.hasRole "initializer" <;>
    first
    | exact (WP.spec_ok _).mpr (.more _)
    | (apply WP.spec_bind (marks.emit_optional_initializer_spec _ _ he)
       intro _ rel
       exact (WP.spec_ok _).mpr (.stop rel))
    | (apply WP.spec_bind (marks.emit_required_after_optional_spec _ _ he)
       intro _ rel
       exact (WP.spec_ok _).mpr (.stop rel))

theorem consider_spec (all : Complete src x) (present : At src x p n)
    (ok : ListRel m xs) (seen later : Bool) :
    consider x p m seen later ⦃ r => Aligned r (Full.Signatures.consider xs n seen later) ⦄ := by
  rw [consider, Full.Signatures.consider]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all present rfl)
  intro k keyRel
  generalize n.atRole "name" = key at keyRel ⊢
  cases keyRel with
  | none => exact (WP.spec_ok _).mpr (.stop .none)
  | @some info key keyOk =>
    apply WP.spec_bind (roles.read_spec (key := 3#usize) (role := "dotDotDotToken") all present rfl)
    intro d dotsRel
    generalize n.atRole "dotDotDotToken" = dots at dotsRel ⊢
    cases dotsRel with
    | none => exact ordinary_spec all present key info.span keyOk.span seen
    | @some hdr dots dotsOk =>
      apply WP.spec_bind (rest_spec all present ok ⟨later, hdr.span, info.span⟩ dots key
        dotsOk.span keyOk.span)
      intro r found
      exact (WP.spec_ok _).mpr (.stop found)

end seedbed_typescript.check.parameter_check
