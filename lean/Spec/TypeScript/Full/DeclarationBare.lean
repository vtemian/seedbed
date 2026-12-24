import Spec.TypeScript.Full.Rules.Declaration
import Spec.TypeScript.Full.CompleteNames

namespace Spec.TypeScript.Full

open Initial

def styledModifiers (ms : Items Node) (ambient : Bool) : Items Node :=
  if ambient then { ms with values := ms.values.map ambientModifier } else ms

def bareDeclaration : Node → Bool
  | .mk _ .classDeclaration (.optionalMany none _) _
  | .mk _ .functionDeclaration (.optionalMany none _) _
  | .mk _ .variableStatement (.optionalMany none _) _
  | .mk _ .typeAliasDeclaration (.optionalMany none _) _
  | .mk _ .interfaceDeclaration (.optionalMany none _) _
  | .mk _ .enumDeclaration (.optionalMany none _) _
  | .mk _ .moduleDeclaration (.optionalMany none _) _
  | .mk _ .importEqualsDeclaration (.optionalMany none _) _
  | .mk _ .importDeclaration (.optionalMany none _) _
  | .mk _ .exportDeclaration (.optionalMany none _) _
  | .mk _ .exportAssignment (.optionalMany none _) _
  | .mk _ .namespaceExportDeclaration (.optionalMany none _) _ => true
  | _ => false

variable {n : Node} {mods : Items Node} {ambient : Bool}

theorem styledModifiers_head (ms : Items Node) (amb : Bool) :
    (styledModifiers ms amb).values.head?.map (·.span.start) = ms.values.head?.map (·.span.start) := by
  cases amb
  · rfl
  unfold styledModifiers
  cases ms.values with
  | nil => rfl
  | cons n => cases n; rfl

theorem declarationModifiers_span (h : bareDeclaration n = true) (ms : Items Node) :
    (declarationModifiers ms n).span = modifiedSpan ms n.span := by
  obtain ⟨_, k, fs, _⟩ := n
  cases k <;> try contradiction
  all_goals cases fs; rfl

private theorem ambient_names (ns : List Node) :
    (ns.map ambientModifier).all Node.completeNames = ns.all Node.completeNames := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons, List.all_cons, List.all_cons, ih]
    cases n
    rw [ambientModifier, Node.completeNames_mk, Node.completeNames_mk]

theorem declarationModifiers_names (h : bareDeclaration n = true) :
    let new := declarationModifiers (styledModifiers mods ambient) n
    new.parameterBody = new.completeNames ∧
      new.completeNames = (mods.values.all Node.completeNames && n.completeNames) := by
  have same : (styledModifiers mods ambient).values.all Node.completeNames =
      mods.values.all Node.completeNames := by
    cases ambient
    · rfl
    · exact ambient_names _
  obtain ⟨_, k, fs, _⟩ := n
  cases k <;> try contradiction
  all_goals
    cases fs with
    | optionalMany old fields =>
      cases old <;> try contradiction
      refine ⟨rfl, ?_⟩
      erw [Node.completeNames_mk, Node.completeNames_mk]
      simp [Fields.children, same]
      rfl

end Spec.TypeScript.Full
