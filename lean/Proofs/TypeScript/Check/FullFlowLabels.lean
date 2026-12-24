import Proofs.TypeScript.Check.FullJumpResult
import Proofs.TypeScript.Check.FullFlowReturn
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.flow

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

structure Control.Rel (hits : Control) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  jumps : hits.jumps.Rel env v
  returns : hits.returns.Rel env v

structure Labels.Rel (hits : Labels) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  duplicate : hits.duplicate.map specSpan = Full.JumpCheck.duplicate.run env v
  breakTarget : hits.break_target.map specSpan = Full.JumpCheck.breakTarget.run env v
  continueTarget : hits.continue_target.map specSpan = Full.JumpCheck.continueTarget.run env v

variable {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem check_control_flow_using (src : Slice U8)
    (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    check_control_flow src x h s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_control_flow]
  apply WP.spec_bind (jump.collect_spec src all node path env bytes)
  intro faults found
  apply WP.spec_bind (returns_spec src all node path env bytes kind)
  intro got returned
  exact (WP.spec_ok _).mpr ⟨found, returned⟩

theorem check_labels_using (src : Slice U8)
    (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) {control : Control}
    (seen : control.Rel env ⟨n, Full.CheckCursor.path fs⟩) :
    check_labels src x h s control ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_labels]
  apply WP.spec_bind (jump.duplicate_spec src all node path env bytes)
  intro issue found
  exact (WP.spec_ok _).mpr ⟨found, seen.jumps.breakTarget, seen.jumps.continueTarget⟩

end seedbed_typescript.check.flow
