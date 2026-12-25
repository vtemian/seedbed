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
import Spec.TypeScript.Full.CheckChoiceAmbientModuleCheck
import Spec.TypeScript.Full.CheckChoiceAttributeCheck
import Spec.TypeScript.Full.CheckChoiceDynamicName
import Spec.TypeScript.Full.CheckChoiceFormCheck
import Spec.TypeScript.Full.CheckChoiceClassPrivate
import Spec.TypeScript.Full.CheckChoiceFieldCheck
import Spec.TypeScript.Full.CheckChoiceClassMemberCheck
import Spec.TypeScript.Full.CheckChoiceOverloadCheck
import Spec.TypeScript.Full.CheckObjectRank
import Spec.TypeScript.Full.CheckDirectiveRun
import Spec.TypeScript.Full.CheckFieldRank
import Spec.TypeScript.Full.CheckStrictRun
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
  | .directives, _ | .strict_names, _ | .class_private, _ | .field_check, _ => true
  | .object_check, _ | .class_member_check, _ | .overload_check, _ => true
  | .ambient_module_check, _ | .attribute_check, _ => true
  | .dynamic_name, _ | .form_check, _ => true
  | r, label => TypeCheck.active r label

def openings : CheckSegment := DirectiveCheck.segment.append StrictCheck.segment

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

def classes : CheckSegment :=
  (CheckSegment.ofGroup ChoiceHeritageCheck.group ChoiceHeritageCheck.registered
    ChoiceHeritageCheck.independent).append
    ((CheckSegment.ofGroup ChoiceClassPrivate.group ChoiceClassPrivate.registered
    ChoiceClassPrivate.independent).append
      ((CheckSegment.ofGroup ChoiceFieldCheck.group ChoiceFieldCheck.registered
    ChoiceFieldCheck.independent).append
        (Fields.segment.append
          (CheckSegment.ofGroup ChoiceDecoratorCheck.group ChoiceDecoratorCheck.registered
    ChoiceDecoratorCheck.independent))))

def members : CheckSegment :=
  (CheckSegment.ofGroup ChoiceModifierCheck.group ChoiceModifierCheck.registered
    ChoiceModifierCheck.independent).append
    ((CheckSegment.ofGroup ChoiceMemberModifier.group ChoiceMemberModifier.registered
    ChoiceMemberModifier.independent).append
      ((CheckSegment.ofGroup ChoiceClassMemberCheck.group ChoiceClassMemberCheck.registered
    ChoiceClassMemberCheck.independent).append
        (CheckSegment.ofGroup ChoiceOverloadCheck.group ChoiceOverloadCheck.registered
    ChoiceOverloadCheck.independent)))

def modules : CheckSegment :=
  (CheckSegment.ofGroup ChoiceModulePlacement.group ChoiceModulePlacement.registered
    ChoiceModulePlacement.independent).append
    ((CheckSegment.ofGroup ChoiceAmbientCheck.group ChoiceAmbientCheck.registered
    ChoiceAmbientCheck.independent).append
      ((CheckSegment.ofGroup ChoiceAmbientModuleCheck.group ChoiceAmbientModuleCheck.registered
    ChoiceAmbientModuleCheck.independent).append
        ((CheckSegment.ofGroup ChoiceNamespaceCheck.group ChoiceNamespaceCheck.registered
    ChoiceNamespaceCheck.independent).append
          ((CheckSegment.ofGroup ChoiceImportClauseCheck.group ChoiceImportClauseCheck.registered
    ChoiceImportClauseCheck.independent).append
            ((CheckSegment.ofGroup ChoiceImportArgument.group ChoiceImportArgument.registered
    ChoiceImportArgument.independent).append
              (CheckSegment.ofGroup ChoiceAttributeCheck.group ChoiceAttributeCheck.registered
    ChoiceAttributeCheck.independent))))))

def late : CheckSegment :=
  (CheckSegment.ofGroup ChoiceDynamicName.group ChoiceDynamicName.registered
    ChoiceDynamicName.independent).append
    (CheckSegment.ofGroup ChoiceFormCheck.group ChoiceFormCheck.registered
      ChoiceFormCheck.independent)

def tail : CheckSegment :=
  TypeCheck.context.append ((SignatureCheck.part _ _ IndexCheck.ranked
    IndexCheck.independent).append
      ((CheckSegment.ofGroup ChoiceTypeOperatorCheck.group ChoiceTypeOperatorCheck.registered
        ChoiceTypeOperatorCheck.independent).append
        (modules.append (VariableCheck.segment.append
          (JSDocCheck.segment.append
            ((CheckSegment.ofMask DialectCheck.active DialectCheck.independent).append late))))))

theorem tail_entries : tail.entries =
    TypeCheck.context.entries ++ (IndexCheck.ranks ++
      (ChoiceTypeOperatorCheck.group.entries ++ (modules.entries ++ (VariableCheck.entries ++
        (JSDocCheck.entries ++ (rankedChecks DialectCheck.active ++ late.entries)))))) := by
  simp only [tail, CheckSegment.append, SignatureCheck.part, CheckSegment.ofGroup,
    VariableCheck.segment, JSDocCheck.segment, CheckSegment.ofMask]

def later : CheckSegment :=
  signatures.append (MethodCheck.methods.append
    (classes.append (members.append (GenericCheck.generics.append
      ((SignatureCheck.part _ _ TupleCheck.ranked TupleCheck.independent).append
        tail)))))

def suffix : CheckSegment :=
  (SignatureCheck.part _ _ OperatorCheck.ranked OperatorCheck.independent).append
    (ContextCheck.segment.append
      (PatternCheck.segment.append (Objects.segment.append
        (ResourceCheck.segment.append later))))

def all : CheckSegment :=
  openings.append (jumps.append (abrupt.append (heads.append
    (WriteCheck.segment.append (targets.append suffix)))))

private theorem ordered : rankedChecks active = all.entries :=
  all.ranked active (by decide +kernel)

theorem ranked : rankedChecks active =
    openings.entries ++ (JumpCheck.entries ++ (AbruptCheck.entries ++ (LoopCheck.heads ++
      (WriteCheck.entries ++ (LoopCheck.targets ++ (OperatorCheck.entries ++
        (ContextCheck.entries ++ (PatternCheck.entries ++ (Objects.segment.entries ++ (ResourceCheck.entries ++
          (signatures.entries ++
          (MethodCheck.methods.entries ++ (classes.entries ++
            (members.entries ++ (GenericCheck.generics.entries ++
              (TupleCheck.group ++ tail.entries)))))))))))))))) := by
  rw [ordered]
  simp only [all, CheckSegment.append, jumps, abrupt, heads, WriteCheck.segment, targets,
    later, suffix, ContextCheck.segment, PatternCheck.segment, ResourceCheck.segment,
    SignatureCheck.part]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ordered]
  exact all.stable

end Spec.TypeScript.Full.FlowCheck
