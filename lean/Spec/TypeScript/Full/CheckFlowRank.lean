import Spec.TypeScript.Full.CheckContextRank
import Spec.TypeScript.Full.CheckWriteRank
import Spec.TypeScript.Full.CheckMethodRank
import Spec.TypeScript.Full.CheckLoopRank

namespace Spec.TypeScript.Full.FlowCheck

def active : CheckMask
  | .control_flow, _ | .labels, _ | .switch, _ | .throw, _
  | .loop_head, _ | .assignment_target, _ | .update_target, _ | .loop_target, _ => true
  | .meta_check, _ | .super_check, _ => true
  | r, label => MethodCheck.active r label

def jumps : CheckSegment := ⟨JumpCheck.entries, JumpCheck.positions, JumpCheck.independent⟩

def abrupt : CheckSegment := ⟨AbruptCheck.entries, AbruptCheck.positions, AbruptCheck.independent⟩

def heads : CheckSegment :=
  ⟨LoopCheck.heads, LoopCheck.head_positions, LoopCheck.head_independent⟩

def targets : CheckSegment :=
  ⟨LoopCheck.targets, LoopCheck.target_positions, LoopCheck.target_independent⟩

def later : CheckSegment :=
  SignatureCheck.signatures.append (MethodCheck.methods.append
    ((SignatureCheck.part _ _ TupleCheck.ranked TupleCheck.independent).append
      (.ofMask IndexCheck.active IndexCheck.independent)))

def suffix : CheckSegment :=
  (SignatureCheck.part _ _ OperatorCheck.ranked OperatorCheck.independent).append
    (ContextCheck.segment.append later)

def all : CheckSegment :=
  jumps.append (abrupt.append (heads.append (WriteCheck.segment.append (targets.append suffix))))

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem ranked : rankedChecks active =
    JumpCheck.entries ++ (AbruptCheck.entries ++ (LoopCheck.heads ++
      (WriteCheck.entries ++ (LoopCheck.targets ++ (OperatorCheck.entries ++
        (ContextCheck.entries ++ (SignatureCheck.signatures.entries ++
          (MethodCheck.methods.entries ++ (TupleCheck.group ++ rankedChecks IndexCheck.active))))))))) := by
  rw [ordered]
  simp only [all, CheckSegment.append, jumps, abrupt, heads, WriteCheck.segment, targets,
    later, suffix, ContextCheck.segment, SignatureCheck.part, CheckSegment.ofMask]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.FlowCheck
