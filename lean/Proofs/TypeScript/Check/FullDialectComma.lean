import Proofs.TypeScript.Parser.FullCheckRoles
import Spec.TypeScript.Full.CheckDialectRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.dialect

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem jsx_eq (tag : Tag) :
    jsx_expression tag = ok (tag.view == .jsxExpression) := by
  cases tag <;> rfl

private theorem binary_eq (tag : Tag) :
    binary_expression tag = ok (tag.view == .binaryExpression) := by
  cases tag <;> rfl

private theorem operand_spec (all : Complete src x) (incoming : At src x h n) :
    comma_operand x h ⦃ r => r.map specSpan = Full.DialectCheck.operand n ⦄ := by
  unfold comma_operand
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [binary_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  by_cases on : n.kind = .binaryExpression
  · simp only [on, ↓reduceIte, Full.DialectCheck.operand, beq_self_eq_true, Bool.true_and]
    apply WP.spec_bind (at_spec (k := 1#usize) (role := "operatorToken") all incoming
      (by rw [on]; rfl))
    intro found left
    generalize n.atRole "operatorToken" = op at left ⊢
    cases left with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some key v present =>
      apply WP.spec_bind (is_comma_token_spec all present)
      rintro _ rfl
      cases eq : v.kind == .commaToken
      · exact (WP.spec_ok _).mpr (by simp [Option.any, eq])
      · exact (WP.spec_ok _).mpr (by simp [Option.any, eq, hdr.span])
  · simp only [on, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    simp [Full.DialectCheck.operand, on]

theorem comma_spec (all : Complete src x) (incoming : At src x h n)
    (env : Full.CheckEnv) (path : List Full.Ancestor) :
    comma x h ⦃ r => r.map specSpan = Full.DialectCheck.comma.run env ⟨n, path⟩ ⦄ := by
  unfold comma
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [jsx_eq, hdr.tag, Std.bind_ok, Full.DialectCheck.comma_run, beq_iff_eq]
  by_cases on : n.kind = .jsxExpression
  · simp only [on, ↓reduceIte]
    apply WP.spec_bind (at_spec (k := 1#usize) (role := "expression") all incoming
      (by rw [on]; rfl))
    intro found left
    generalize n.atRole "expression" = expr at left ⊢
    cases left with
    | none => exact (WP.spec_ok _).mpr rfl
    | some present => exact operand_spec all present
  · simp only [on, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.dialect
