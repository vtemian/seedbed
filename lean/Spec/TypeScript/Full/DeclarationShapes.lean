import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress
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

private theorem produces_fnDecl : Produces functionDeclaration Bare := by
  refine Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ ?_))
  all_goals apply built <;> rintro _ ⟨_, _, _, _, _, _, _, _⟩ <;> rfl

private theorem produces_classDecl : Produces classDeclaration Bare := by
  unfold classDeclaration classCore
  refine Produces.tag (Produces.build ?_)
  rintro _ ⟨_, _, _, _, _, _, _⟩
  rfl

private theorem produces_alias : Produces typeAliasDeclaration Bare := by
  apply built
  rintro _ ⟨⟨_, _, _⟩, _, _, _⟩
  rfl

private theorem produces_interfaceDecl : Produces interfaceDeclaration Bare := by
  apply built
  rintro _ ⟨⟨_, _, _⟩, _, _⟩
  rfl

private theorem produces_enumDecl : Produces enumDeclaration Bare := by
  apply built
  rintro _ ⟨_, _, _⟩
  rfl

private theorem produces_moduleDecl : Produces moduleDeclaration Bare := by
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

private theorem produces_equals : Produces importEqualsDeclaration Bare := by
  refine Produces.choice ?_ ?_
  all_goals apply built <;> rintro _ ⟨_, _, _, _, _, _⟩ <;> rfl

private theorem produces_imports : Produces importDeclaration Bare := by
  refine Produces.choice ?_ (Produces.choice ?_ ?_)
  all_goals apply built <;> rintro _ ⟨_, ⟨_, _⟩, _, _⟩ <;> rfl

private theorem produces_defaultValue : Produces exportDefault Bare := by
  apply built
  rintro _ ⟨_, _, _, _⟩
  rfl

private theorem produces_assignment : Produces exportAssignment Bare := by
  apply built
  rintro _ ⟨_, _, _, _⟩
  rfl

private theorem produces_namespaceExport : Produces namespaceExportDeclaration Bare := by
  apply built
  rintro _ ⟨_, _, _, _, _⟩
  rfl

private theorem produces_exports : Produces exportDeclaration Bare := by
  refine Produces.choice ?_ (Produces.choice ?_ ?_)
  all_goals apply built <;> rintro _ ⟨_, _, _, _, _⟩ <;> rfl

private theorem produces_variableDecl : Produces variableStatement Bare := by
  refine Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ (Produces.choice ?_ ?_)))
  all_goals apply built <;> rintro _ ⟨_, _, _⟩ <;> rfl

private theorem read_bare {src : Read.Input} {ctx : Context} {d pos stop : Nat}
    {n : Node} {tr : Derivation} {p : DeclarationPart}
    (hit : p.read (Read.run grammar src d) ctx pos = .hit n stop tr) : bareDeclaration n = true := by
  cases p with
  | fnDecl => exact Produces.runHit functionDeclaration (R := Bare) (by intros; rfl) produces_fnDecl hit
  | classDecl => exact Produces.runHit classDeclaration (R := Bare) (by intros; rfl) produces_classDecl hit
  | alias => exact Produces.runHit typeAliasDeclaration (R := Bare) (by intros; rfl) produces_alias hit
  | interfaceDecl => exact Produces.runHit interfaceDeclaration (R := Bare) (by intros; rfl) produces_interfaceDecl hit
  | enumDecl => exact Produces.runHit enumDeclaration (R := Bare) (by intros; rfl) produces_enumDecl hit
  | moduleDecl => exact Produces.runHit moduleDeclaration (R := Bare) (by intros; rfl) produces_moduleDecl hit
  | equals => exact Produces.runHit importEqualsDeclaration (R := Bare) (by intros; rfl) produces_equals hit
  | imports => exact Produces.runHit importDeclaration (R := Bare) (by intros; rfl) produces_imports hit
  | defaultValue => exact Produces.runHit exportDefault (R := Bare) (by intros; rfl) produces_defaultValue hit
  | assignment => exact Produces.runHit exportAssignment (R := Bare) (by intros; rfl) produces_assignment hit
  | namespaceExport => exact Produces.runHit namespaceExportDeclaration (R := Bare) (by intros; rfl) produces_namespaceExport hit
  | exports => exact Produces.runHit exportDeclaration (R := Bare) (by intros; rfl) produces_exports hit
  | variableDecl => exact Produces.runHit variableStatement (R := Bare) (by intros; rfl) produces_variableDecl hit

variable {src : Read.Input} {ctx : Context} {pos stop d : Nat} {n : Node}
  {tr : Derivation} {extra : Rule → Bool} {style : DeclarationStyle}

private theorem read_hit {p : DeclarationPart}
    (hit : p.read (Read.run (incremental extra) src d) ctx pos = .hit n stop tr) :
    bareDeclaration n = true ∧ pos ≤ stop := by
  constructor
  · apply read_bare (p := p) (src := src) (ctx := ctx) (pos := pos) (d := d)
      (stop := stop) (tr := tr)
    cases p <;> simp only [DeclarationPart.read] at hit ⊢ <;> exact incremental_hit_full hit
  · cases p <;> simp only [DeclarationPart.read] at hit <;> exact Read.run_hit_le hit

private theorem queue_hit {ps : List DeclarationPart}
    (hit : DeclarationPart.steps (Read.run (incremental extra) src d) ctx pos style ps =
        .hit n stop tr) : bareDeclaration n = true ∧ pos ≤ stop := by
  induction ps with
  | nil => cases hit
  | cons p ps ih =>
    rw [DeclarationPart.steps] at hit
    unfold choiceReply at hit
    split at hit
    · exact ih hit
    · exact read_hit hit

theorem declarationWork_hit
    (hit : declarationWork src (Read.run (incremental extra) src d) ctx pos style = .hit n stop tr) :
    bareDeclaration n = true ∧ pos ≤ stop := by
  rw [declarationWork] at hit
  split at hit
  · contradiction
  · exact queue_hit hit

end Spec.TypeScript.Full
