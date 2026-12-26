import Proofs.TypeScript.Check.FullDialectArrow
import Proofs.TypeScript.Check.FullDialectComma
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.dialect

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

def Angle.entry : Angle → Full.SyntaxCheck
  | .Assertion => Full.DialectCheck.assertion
  | .Arrow => Full.DialectCheck.arrow

private theorem restricted_eq (k : parser.full.file.FileKind) :
    restricted k = ok k.spec.restrictAngles := by
  cases k <;> rfl

private theorem assertion_eq (tag : Tag) :
    assertion_expression tag = ok (tag.view == .typeAssertionExpression) := by
  cases tag <;> rfl

private theorem arrow_eq (tag : Tag) :
    arrow_function tag = ok (tag.view == .arrowFunction) := by
  cases tag <;> rfl

theorem check_angle_check_using {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (incoming : At src x h n) (env : Full.CheckEnv)
    (kind : x.source_kind.spec = env.kind) (path : List Full.Ancestor) (angle : Angle) :
    check_angle_check x h angle ⦃ r => r.map specSpan = angle.entry.run env ⟨n, path⟩ ⦄ := by
  rw [check_angle_check, SourceFile.kind, Std.bind_ok, restricted_eq, kind, Std.bind_ok]
  cases active : env.kind.restrictAngles
  · cases angle <;> apply (WP.spec_ok _).mpr
    · rw [Angle.entry, Full.DialectCheck.assertion_run, active]
      rfl
    · rw [Angle.entry, Full.DialectCheck.arrow_run, active]
      rfl
  · apply WP.spec_bind (all.header incoming)
    rintro _ ⟨info, rfl, hdr⟩
    cases angle with
    | Assertion =>
      simp only [Angle.entry, assertion_eq, hdr.tag, Std.bind_ok,
        Full.DialectCheck.assertion_run, active, Bool.true_and]
      split
      · exact (WP.spec_ok _).mpr (congrArg some hdr.span)
      · exact (WP.spec_ok _).mpr rfl
    | Arrow =>
      simp only [Angle.entry, arrow_eq, hdr.tag, Std.bind_ok,
        Full.DialectCheck.arrow_run, active, ↓reduceIte, beq_iff_eq]
      split
      next on => exact arrow_spec all incoming on
      next => exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.dialect
