import Proofs.TypeScript.Check.FullEnum
import Proofs.TypeScript.Parser.FullCheckEdges
import Proofs.TypeScript.Parser.FullCheckEvaluate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript
open check_stack source_file

theorem enum_priority : ENUM_MEMBER_PRIVATE_NAME.val = 328 := by
  unfold ENUM_MEMBER_PRIVATE_NAME
  rfl

def ops (x : SourceFile) : Operations :=
  ⟨check_view.next x, fun h _ => evaluate x h⟩

variable {src : Source} {x : SourceFile}

theorem evaluate_spec (all : check_view.Complete src x)
    {h : Handle} {n : Full.Node} (node : check_view.At src x h n)
    (env : Full.CheckEnv) (path : List Full.Ancestor) :
    Implements env ⟨n, path⟩ (Full.rankedChecks Full.EnumCheck.active) (evaluate x h) := by
  intro b a previous
  rw [evaluate, Full.EnumCheck.ranked]
  apply WP.spec_bind (check.check_enum_member_check_using all node)
  intro found hit
  have index : Full.syntaxChecks[ENUM_MEMBER_PRIVATE_NAME.val]? = some Full.EnumCheck.entry := by
    rw [enum_priority]
    exact Full.EnumCheck.index
  have step := record_spec (env := env) (v := ⟨n, path⟩) (s := found) index hit previous
  rw [enum_priority] at step
  cases found with
  | none => cases b <;> exact step
  | some => exact step

theorem sound (all : check_view.Complete src x) (env : Full.CheckEnv) :
    Sound (ops x) (check_view.projection src x)
      (Full.visitBest (Full.rankedChecks Full.EnumCheck.active) env) := by
  refine Sound.independent ?_ Full.EnumCheck.independent ?_
  · intro h n c edges node suffix
    exact check_view.next_spec all node suffix
  · intro h n s fs node _
    exact evaluate_spec all node env (Full.CheckCursor.path fs)

end seedbed_typescript.parser.full.checked
