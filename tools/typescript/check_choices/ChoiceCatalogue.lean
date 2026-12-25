import Lean.Data.Json
import Spec.TypeScript.Full.CheckChoiceFields

open Lean Spec.TypeScript Spec.TypeScript.Full

private structure Family where
  rule : Rule
  chooser : String
  block : String
  separate : List String

private def groups : List Family :=
  [⟨.parameter_check, "parameterIssue", "parameterChecks", []⟩,
   ⟨.receiver_check, "receiverIssue", "receiverChecks", []⟩,
   ⟨.parameter_property, "propertyIssue", "receiverChecks", []⟩,
   ⟨.accessor_check, "accessorIssue", "accessorChecks", []⟩,
   ⟨.constructor_check, "constructorIssue", "accessorChecks", []⟩,
   ⟨.method_check, "methodIssue", "methodChecks", []⟩,
   ⟨.generator_check, "generatorIssue", "methodChecks", []⟩,
   ⟨.heritage_check, "heritageIssue", "heritageChecks", []⟩,
   ⟨.decorator_check, "decoratorIssue", "decoratorChecks", []⟩,
   ⟨.generic_parameter, "genericIssue", "genericChecks", []⟩,
   ⟨.reserved_type_name, "reservedDeclaration", "genericChecks", []⟩,
   ⟨.angle_list, "angleIssue", "angleListChecks", []⟩,
   ⟨.type_context, "typeContextIssue", "typeContextChecks", []⟩,
   ⟨.predicate_check, "predicateIssue", "predicateChecks", []⟩,
   ⟨.type_operator_check, "typeOperatorIssue", "typeOperatorChecks", []⟩,
   ⟨.modifier_check, "modifierCheckIssue", "modifierChecks", []⟩,
   ⟨.member_modifier, "memberModifierIssue", "memberChecks", []⟩,
   ⟨.module_placement, "placementIssue", "placementChecks", []⟩,
   ⟨.ambient_check, "ambientIssue", "ambientChecks", []⟩,
   ⟨.namespace_check, "namespaceIssue", "namespaceChecks", []⟩,
   ⟨.import_clause_check, "importClauseIssue", "importClauseChecks", []⟩,
   ⟨.import_argument, "importArgumentIssue", "importArgumentChecks", []⟩,
   ⟨.class_private, "privateIssue", "privateChecks", []⟩,
   ⟨.field_check, "fieldProblem", "fieldChecks", ["abstract_initializer"]⟩,
   ⟨.ambient_module_check, "ambientModuleIssue", "ambientModuleChecks", []⟩,
   ⟨.attribute_check, "attributeIssue", "attributeChecks", []⟩,
   ⟨.dynamic_name, "dynamicNameIssue", "dynamicNameChecks", []⟩,
   ⟨.form_check, "formIssue", "formChecks", []⟩,
   ⟨.object_check, "duplicateIssue", "objectChecks",
     ["cover_default", "optional", "definite", "private_name", "bigint_name", "computed_comma"]⟩,
   ⟨.class_member_check, "classPairIssue", "classPairChecks", []⟩,
   ⟨.overload_check, "overloadIssue", "overloadChecks", []⟩]

private def blocks : List (String × List SyntaxCheck) :=
  [("objectChecks", objectChecks), ("resourceChecks", resourceChecks),
   ("parameterChecks", parameterChecks), ("receiverChecks", receiverChecks),
   ("suspensionChecks", suspensionChecks), ("accessorChecks", accessorChecks),
   ("methodChecks", methodChecks), ("heritageChecks", heritageChecks),
   ("privateChecks", privateChecks), ("fieldChecks", fieldChecks),
   ("decoratorChecks", decoratorChecks), ("modifierChecks", modifierChecks),
   ("memberChecks", memberChecks), ("classPairChecks", classPairChecks),
   ("overloadChecks", overloadChecks), ("genericChecks", genericChecks),
   ("angleListChecks", angleListChecks), ("tupleChecks", tupleChecks),
   ("typeContextChecks", typeContextChecks), ("predicateChecks", predicateChecks),
   ("indexChecks", indexChecks), ("typeOperatorChecks", typeOperatorChecks),
   ("placementChecks", placementChecks), ("ambientChecks", ambientChecks),
   ("ambientModuleChecks", ambientModuleChecks), ("namespaceChecks", namespaceChecks),
   ("importClauseChecks", importClauseChecks), ("importArgumentChecks", importArgumentChecks),
   ("attributeChecks", attributeChecks), ("regexChecks", regexChecks),
   ("variableChecks", variableChecks), ("localChecks", localChecks),
   ("dialectChecks", dialectChecks), ("dynamicNameChecks", dynamicNameChecks),
   ("formChecks", formChecks)]

private def armJson {r : Rule} (plan : ChoicePlan.Plan r) (arm : ChoicePlan.Arm r) : Json :=
  let slots := plan.owner.layout.zipIdx
  let found := slots.find? fun p => p.1.name == arm.probe.role
  let many := found.any fun p => match p.1 with
    | .many _ | .optionalMany _ => true
    | _ => false
  let selector := match arm.probe.selector with
    | .childSpan => "child_span"
    | .innerRange => "inner_range"
  Json.mkObj [("label", toJson arm.key.val), ("role", toJson arm.probe.role),
    ("selector", toJson selector), ("slot", toJson (found.map Prod.snd)),
    ("many", toJson many)]

private def planJson {r : Rule} (plan : ChoicePlan.Plan r) (decl proof : String) : Json :=
  Json.mkObj [("rule", toJson r.name), ("tag", toJson plan.owner.name),
    ("plan", toJson decl), ("equation", toJson proof),
    ("arms", toJson (plan.arms.map (armJson plan)))]

private def declaration (f : Family) : Json :=
  Json.mkObj [("rule", toJson f.rule.name), ("classifier", toJson f.chooser),
    ("block", toJson f.block),
    ("choices", toJson (f.rule.choices.map Subtype.val)), ("separate", toJson f.separate)]

def main : IO Unit := do
  let positions := checkAlternatives.map fun (rule, label) => (rule.name, label)
  IO.println (Json.mkObj [
    ("entries", toJson positions), ("groups", toJson (groups.map declaration)),
    ("blocks", toJson (blocks.map fun (key, xs) => (key, xs.length))),
    ("plans", toJson [planJson ChoicePlan.ctorPlan "ctorPlan" "ctor_exact"])]).compress
