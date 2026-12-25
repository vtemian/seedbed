import Proofs.TypeScript.Check.RegexPattern
import Proofs.TypeScript.Check.RegexBuild
import Proofs.TypeScript.Check.RegexSplit
import Proofs.TypeScript.Lexical.RegexpLiteral
import Proofs.TypeScript.Parser.FullCheckComplete
import Spec.TypeScript.Regex.Validate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex

open Spec.TypeScript parser.full.check_stack
open view log context

theorem literal_problem_spec (src : Slice U8) (span : text.Span) :
    literal_problem src span ⦃ r =>
      Winner r (bestOf (Regex.diagnostics (specSource src) (specSpan span))) ⦄ := by
  unfold literal_problem
  apply WP.spec_bind (scanner.regexp.scan_regexp_literal_spec src span.start)
  intro r hr
  unfold Regex.diagnostics
  rw [show (specSpan span).start = span.start.val from rfl, ← hr]
  cases r with
  | Err e => exact (WP.spec_ok _).mpr .none
  | Ok o =>
    cases o with
    | none => exact (WP.spec_ok _).mpr .none
    | some literal =>
      obtain ⟨start, body, close_, stop⟩ := regexpLiteral_valid hr.symm
      dsimp only [specLex, Option.map_some]
      have begin_ : literal.span.start.val = span.start.val := start
      by_cases same : literal.span.stop = span.stop
      case neg =>
        have off : ¬ ((scanner.regexp.specLiteral literal).span == specSpan span) = true := by
          rw [beq_iff_eq]
          intro e
          exact same (UScalar.eq_of_val_eq (congrArg Span.stop e))
        rw [ite_eq_left (bne_iff_ne.mpr same), ite_eq_right off]
        exact (WP.spec_ok _).mpr .none
      have on : ((scanner.regexp.specLiteral literal).span == specSpan span) = true := by
        rw [beq_iff_eq]
        exact congrArg₂ Span.mk begin_ (congrArg (·.val) same)
      rw [ite_eq_right (by simp [same]), ite_eq_left on]
      have bounds_ : span.start.val + 1 < literal.close.val ∧
          literal.close.val + 1 ≤ literal.span.stop.val := ⟨body, close_⟩
      step as ⟨log, t⟩
      step as ⟨i, hi⟩
      apply WP.spec_bind (view_spec src i literal.span.stop (.inl (by scalar_tac)))
      rintro flags ⟨fits, hf⟩
      apply WP.spec_bind (_root_.seedbed_typescript.check.regex.flags.read_flags_spec fits t)
      rintro ⟨mode, log1⟩ ⟨hm, t1⟩
      simp only [Std.uncurry_apply_pair]
      step as ⟨j, hj⟩
      apply WP.spec_bind (view_spec src j literal.close (.inr ⟨by scalar_tac, by scalar_tac⟩))
      rintro input ⟨fits2, hv⟩
      apply WP.spec_bind (name.has_named_capture_spec fits2)
      intro named hn
      apply WP.spec_bind (pattern.pattern_spec (ctx := ⟨input, mode, named⟩) fits2 hn t1)
      intro log2 t2
      refine (WP.spec_ok _).mpr ?_
      have last := t2.best
      dsimp only at last
      have flags_ : Regex.flags (specSource src) (scanner.regexp.specLiteral literal) = flags.spec := by
        rw [hf, hi]
        rfl
      have body_ : Regex.body (specSource src) (scanner.regexp.specLiteral literal) = input.spec := by
        rw [hv, hj, ← begin_]
        rfl
      unfold bestOf Regex.reports
      rw [flags_, body_]
      dsimp only
      rw [← Seen.distinct ⟨none, none⟩, List.foldl_append, ← hm]
      exact last

open parser.full in
theorem check_regex_using (src : Slice U8) {x : source_file.SourceFile}
    (_all : check_view.Complete (specSource src) x) {h : Handle} {n : Full.Node}
    (_node : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) :
    check_regex src x h info ⦃ r => Winner r (regexBest env n) ⦄ := by
  rw [check_regex]
  rw [regexBest, bytes, ← hdr.span, ← hdr.tag]
  obtain ⟨tag, span, marks⟩ := info
  dsimp only
  have quiet (off : tag ≠ .RegularExpressionLiteral) :
      Winner none (if tag.view == .regularExpressionLiteral then
        bestOf (Regex.diagnostics (specSource src) (specSpan span)) else none) := by
    rw [ite_eq_right (by rwa [beq_iff_eq, ← check_view.Tag.regular_expression_literal_iff])]
    exact .none
  by_cases on : tag = .RegularExpressionLiteral
  · subst on
    dsimp only
    rw [Std.bind_ok, ite_eq_left rfl]
    exact literal_problem_spec src span
  · have silent := quiet on
    generalize (if tag.view == .regularExpressionLiteral then
      bestOf (Regex.diagnostics (specSource src) (specSpan span)) else none) = answer at silent ⊢
    cases tag <;> first
      | exact (on rfl).elim
      | (dsimp only
         rw [Std.bind_ok, ite_eq_right Bool.false_ne_true]
         exact (WP.spec_ok _).mpr silent)

end seedbed_typescript.check.regex
