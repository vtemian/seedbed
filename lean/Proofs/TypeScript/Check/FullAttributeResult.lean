import Proofs.TypeScript.Check.FullAttributeLoop
import Proofs.TypeScript.Check.FullDialectComma
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.dialect

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

def Jsx.Rel (r : Jsx) (env : Full.CheckEnv) (v : Full.Visit) : Prop :=
  r.duplicate.map specSpan = Full.DialectCheck.duplicate.run env v ∧
  r.empty.map specSpan = Full.DialectCheck.empty.run env v ∧
  r.comma.map specSpan = Full.DialectCheck.comma.run env v

private theorem from_problem (env : Full.CheckEnv) (v : Full.Visit) (p : attribute.Problem)
    (value : attribute.report p = Full.AttributeCheck.result env.src v.node) :
    (p.bind fun x => if x.1 then some (specSpan x.2) else none) =
      Full.DialectCheck.duplicate.run env v ∧
    (p.bind fun x => if x.1 then none else some (specSpan x.2)) =
      Full.DialectCheck.empty.run env v := by
  have dup := Full.AttributeCheck.selected true env v
  have empty := Full.AttributeCheck.selected false env v
  rw [← value] at dup empty
  rcases p with _ | ⟨_ | _, s⟩ <;> exact ⟨dup, empty⟩

theorem check_jsx_check_using (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete (specSource src) x) (incoming : At (specSource src) x h n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) (path : List Full.Ancestor) :
    check_jsx_check src x h ⦃ r => r.Rel env ⟨n, path⟩ ⦄ := by
  rw [check_jsx_check]
  apply WP.spec_bind (attribute.attribute_problem_using src all incoming)
  intro p valid
  have matched : attribute.report p = Full.AttributeCheck.result env.src n := by
    rw [bytes]
    exact valid
  obtain ⟨dup, empty⟩ := from_problem env ⟨n, path⟩ p matched
  rcases p with _ | ⟨_ | _, s⟩
  all_goals simp only [Std.bind_ok]
  all_goals
    apply WP.spec_bind (comma_spec all incoming env path)
    intro span correct
    exact (WP.spec_ok _).mpr ⟨dup, empty, correct⟩

end seedbed_typescript.check.dialect
