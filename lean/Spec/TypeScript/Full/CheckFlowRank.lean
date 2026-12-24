import Spec.TypeScript.Full.CheckContextRank
import Spec.TypeScript.Full.CheckSuspensionRank
import Spec.TypeScript.Full.CheckPatternRank
import Spec.TypeScript.Full.CheckResourceRank
import Spec.TypeScript.Full.CheckVariableRank
import Spec.TypeScript.Full.CheckChoiceParameterProperty
import Spec.TypeScript.Full.CheckChoiceModifierCheck
import Spec.TypeScript.Full.CheckChoiceMemberModifier
import Spec.TypeScript.Full.CheckChoiceModulePlacement
import Spec.TypeScript.Full.CheckChoiceAmbientCheck
import Spec.TypeScript.Full.CheckChoiceNamespaceCheck
import Spec.TypeScript.Full.CheckChoiceImportClauseCheck
import Spec.TypeScript.Full.CheckChoiceImportArgument
import Spec.TypeScript.Full.CheckWriteRank
import Spec.TypeScript.Full.CheckTypeRank
import Spec.TypeScript.Full.CheckLoopRank

namespace Spec.TypeScript.Full.FlowCheck

def active : CheckMask
  | .control_flow, _ | .labels, _ | .switch, _ | .throw, _
  | .loop_head, _ | .assignment_target, _ | .update_target, _ | .loop_target, _ => true
  | .meta_check, _ | .private_check, _ | .super_check, _ => true
  | .rest_pattern, _ | .spread_pattern, _ | .variable_context, _ | .parameter_property, _ => true
  | .variable_list, _ | .variable_binding, _ => true
  | .await_check, _ | .yield_check, _ | .parameter_default, _ => true
  | .modifier_check, _ | .member_modifier, _ | .module_placement, _ | .ambient_check, _ => true
  | .namespace_check, _ | .import_clause_check, _ | .import_argument, _ => true
  | r, label => TypeCheck.active r label

def jumps : CheckSegment := ⟨JumpCheck.entries, JumpCheck.positions, JumpCheck.independent⟩

def abrupt : CheckSegment := ⟨AbruptCheck.entries, AbruptCheck.positions, AbruptCheck.independent⟩

def heads : CheckSegment :=
  ⟨LoopCheck.heads, LoopCheck.head_positions, LoopCheck.head_independent⟩

def targets : CheckSegment :=
  ⟨LoopCheck.targets, LoopCheck.target_positions, LoopCheck.target_independent⟩

def signatures : CheckSegment :=
  (CheckSegment.ofGroup ChoiceParameterCheck.group ChoiceParameterCheck.registered
    ChoiceParameterCheck.independent).append
    ((CheckSegment.ofGroup ChoiceReceiverCheck.group ChoiceReceiverCheck.registered
      ChoiceReceiverCheck.independent).append
      ((CheckSegment.ofGroup ChoiceParameterProperty.group ChoiceParameterProperty.registered
        ChoiceParameterProperty.independent).append
        (SuspensionCheck.segment.append
          (.ofGroup ChoiceAccessorCheck.group ChoiceAccessorCheck.registered
            ChoiceAccessorCheck.independent))))

def members : CheckSegment :=
  (CheckSegment.ofGroup ChoiceModifierCheck.group ChoiceModifierCheck.registered
    ChoiceModifierCheck.independent).append
    (CheckSegment.ofGroup ChoiceMemberModifier.group ChoiceMemberModifier.registered
    ChoiceMemberModifier.independent)

def modules : CheckSegment :=
  (CheckSegment.ofGroup ChoiceModulePlacement.group ChoiceModulePlacement.registered
    ChoiceModulePlacement.independent).append
    ((CheckSegment.ofGroup ChoiceAmbientCheck.group ChoiceAmbientCheck.registered
    ChoiceAmbientCheck.independent).append
      ((CheckSegment.ofGroup ChoiceNamespaceCheck.group ChoiceNamespaceCheck.registered
    ChoiceNamespaceCheck.independent).append
        ((CheckSegment.ofGroup ChoiceImportClauseCheck.group ChoiceImportClauseCheck.registered
    ChoiceImportClauseCheck.independent).append
          (CheckSegment.ofGroup ChoiceImportArgument.group ChoiceImportArgument.registered
    ChoiceImportArgument.independent))))

def tail : CheckSegment :=
  TypeCheck.context.append ((SignatureCheck.part _ _ IndexCheck.ranked
    IndexCheck.independent).append
      ((CheckSegment.ofGroup ChoiceTypeOperatorCheck.group ChoiceTypeOperatorCheck.registered
        ChoiceTypeOperatorCheck.independent).append
        (modules.append (VariableCheck.segment.append
          (JSDocCheck.segment.append (.ofMask DialectCheck.active DialectCheck.independent))))))

theorem tail_entries : tail.entries =
    TypeCheck.context.entries ++ (IndexCheck.ranks ++
      (ChoiceTypeOperatorCheck.group.entries ++ (modules.entries ++ (VariableCheck.entries ++
        (JSDocCheck.entries ++ rankedChecks DialectCheck.active))))) := by
  simp only [tail, CheckSegment.append, SignatureCheck.part, CheckSegment.ofGroup,
    VariableCheck.segment, JSDocCheck.segment, CheckSegment.ofMask]

def later : CheckSegment :=
  signatures.append (MethodCheck.methods.append
    (HeritageCheck.classes.append (members.append (GenericCheck.generics.append
      ((SignatureCheck.part _ _ TupleCheck.ranked TupleCheck.independent).append
        tail)))))

def suffix : CheckSegment :=
  (SignatureCheck.part _ _ OperatorCheck.ranked OperatorCheck.independent).append
    (ContextCheck.segment.append
      (PatternCheck.segment.append (ResourceCheck.segment.append later)))

def all : CheckSegment :=
  jumps.append (abrupt.append (heads.append (WriteCheck.segment.append (targets.append suffix))))

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem ranked : rankedChecks active =
    JumpCheck.entries ++ (AbruptCheck.entries ++ (LoopCheck.heads ++
      (WriteCheck.entries ++ (LoopCheck.targets ++ (OperatorCheck.entries ++
        (ContextCheck.entries ++ (PatternCheck.entries ++ (ResourceCheck.entries ++
          (signatures.entries ++
          (MethodCheck.methods.entries ++ (HeritageCheck.classes.entries ++
            (members.entries ++ (GenericCheck.generics.entries ++
              (TupleCheck.group ++ tail.entries)))))))))))))) := by
  rw [ordered]
  simp only [all, CheckSegment.append, jumps, abrupt, heads, WriteCheck.segment, targets,
    later, suffix, ContextCheck.segment, PatternCheck.segment, ResourceCheck.segment,
    SignatureCheck.part]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.FlowCheck
