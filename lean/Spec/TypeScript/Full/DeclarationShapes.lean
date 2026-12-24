import Spec.TypeScript.Full.DeclarationGroupRun
import Spec.TypeScript.Full.Produces
import Spec.TypeScript.Full.SpreadRun
import Spec.TypeScript.RunHitLe

namespace Spec.TypeScript.Full

open Initial

private def Bare (n : Node) : Prop := bareDeclaration n = true

private theorem built {r : Rule} {α : Type} {a : Body r α} {label : Alternative r}
    {build : Context → α → Node} (shape : ∀ c v, Bare (build c v)) :
    Produces (.tag label (.mapWithContext build a)) Bare := Produces.tag (Produces.build shape)

private theorem read_bare {src : Source} {ctx : Context} {d pos stop : Nat}
    {n : Node} {tr : Derivation} {p : DeclarationPart}
    (hit : p.read (run grammar src d) ctx pos = .hit n stop tr) : bareDeclaration n = true := by
  cases p with
  | fnDecl =>
    refine Produces.runHit functionDeclaration (R := Bare) (by intros; rfl) ?_ hit
    repeat' apply Produces.choice
    all_goals apply built <;> rintro _ ⟨_, _, _, _, _, _, _, _⟩ <;> rfl
  | classDecl =>
    refine Produces.runHit classDeclaration (R := Bare) (by intros; rfl) ?_ hit
    apply built
    rintro _ ⟨_, _, _, _, _, _, _⟩
    rfl
  | alias =>
    refine Produces.runHit typeAliasDeclaration (R := Bare) (by intros; rfl) ?_ hit
    apply built
    rintro _ ⟨⟨_, _, _⟩, _, _, _⟩
    rfl
  | interfaceDecl =>
    refine Produces.runHit interfaceDeclaration (R := Bare) (by intros; rfl) ?_ hit
    apply built
    rintro _ ⟨⟨_, _, _⟩, _, _⟩
    rfl
  | enumDecl =>
    refine Produces.runHit enumDeclaration (R := Bare) (by intros; rfl) ?_ hit
    apply built
    rintro _ ⟨_, _, _⟩
    rfl
  | moduleDecl =>
    refine Produces.runHit moduleDeclaration (R := Bare) (by intros; rfl) ?_ hit
    apply Produces.choice
    · refine Produces.tag (Produces.ofRule namespaceBody (by intros; rfl) ?_)
      apply Produces.choice <;> apply built <;> rintro _ ⟨_, _, _, _⟩ <;> rfl
    apply Produces.choice
    · refine Produces.tag (Produces.ofRule ambientModule (by intros; rfl) ?_)
      apply built
      rintro _ ⟨_, _, _, _⟩
      rfl
    refine Produces.tag (Produces.ofRule globalAugmentation (by intros; rfl) ?_)
    apply built
    rintro _ ⟨_, _, _, _⟩
    rfl
  | equals =>
    refine Produces.runHit importEqualsDeclaration (R := Bare) (by intros; rfl) ?_ hit
    repeat' apply Produces.choice
    all_goals apply built <;> rintro _ ⟨_, _, _, _, _, _⟩ <;> rfl
  | imports =>
    refine Produces.runHit importDeclaration (R := Bare) (by intros; rfl) ?_ hit
    repeat' apply Produces.choice
    all_goals apply built <;> rintro _ ⟨_, ⟨_, _⟩, _, _⟩ <;> rfl
  | defaultValue =>
    refine Produces.runHit exportDefault (R := Bare) (by intros; rfl) ?_ hit
    apply built
    rintro _ ⟨_, _, _, _⟩
    rfl
  | assignment =>
    refine Produces.runHit exportAssignment (R := Bare) (by intros; rfl) ?_ hit
    apply built
    rintro _ ⟨_, _, _, _⟩
    rfl
  | namespaceExport =>
    refine Produces.runHit namespaceExportDeclaration (R := Bare) (by intros; rfl) ?_ hit
    apply built
    rintro _ ⟨_, _, _, _, _⟩
    rfl
  | exports =>
    refine Produces.runHit exportDeclaration (R := Bare) (by intros; rfl) ?_ hit
    repeat' apply Produces.choice
    all_goals apply built <;> rintro _ ⟨_, _, _, _, _⟩ <;> rfl
  | variableDecl =>
    refine Produces.runHit variableStatement (R := Bare) (by intros; rfl) ?_ hit
    repeat' apply Produces.choice
    all_goals apply built <;> rintro _ ⟨_, _, _⟩ <;> rfl

variable {src : Source} {ctx : Context} {pos stop d : Nat} {n : Node}
  {tr : Derivation} {extra : Rule → Bool} {style : DeclarationStyle}

private theorem read_hit {p : DeclarationPart}
    (hit : p.read (run (incremental extra) src d) ctx pos = .hit n stop tr) :
    bareDeclaration n = true ∧ pos ≤ stop := by
  constructor
  · apply read_bare (p := p) (src := src) (ctx := ctx) (pos := pos) (d := d)
      (stop := stop) (tr := tr)
    cases p <;> simp only [DeclarationPart.read] at hit ⊢ <;> exact incremental_hit_full hit
  · cases p <;> simp only [DeclarationPart.read] at hit <;> exact Initial.run_hit_le hit

private theorem queue_hit {ps : List DeclarationPart}
    (hit : DeclarationPart.steps (run (incremental extra) src d) ctx pos style ps =
        .hit n stop tr) : bareDeclaration n = true ∧ pos ≤ stop := by
  induction ps with
  | nil => cases hit
  | cons p ps ih =>
    rw [DeclarationPart.steps, choiceReply] at hit
    split at hit
    · exact ih hit
    · exact read_hit hit

theorem declarationWork_hit
    (hit : declarationWork src (run (incremental extra) src d) ctx pos style = .hit n stop tr) :
    bareDeclaration n = true ∧ pos ≤ stop := by
  rw [declarationWork] at hit
  split at hit
  · contradiction
  · exact queue_hit hit

end Spec.TypeScript.Full
