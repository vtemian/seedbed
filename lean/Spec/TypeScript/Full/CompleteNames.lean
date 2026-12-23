import Spec.TypeScript.Full.Rules.CallableType

namespace Spec.TypeScript.Full

def Node.presentName (n : Node) : Bool :=
  n.kind != .identifier || n.span.start != n.span.stop

def Node.completeNames (n : Node) : Bool :=
  n.preorder.all presentName

def Node.parameterBody : Node → Bool
  | .mk _ .parameter (.optionalMany _ fs) _ => fs.children.all completeNames
  | n => n.completeNames

theorem Node.completeNames_eq (n : Node) :
    n.completeNames = (n.presentName && n.children.all completeNames) := by
  rw [completeNames, preorder_eq, List.all_cons]
  congr 1
  induction n.children with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.all_append, ih, List.all_cons]; rfl

theorem Node.completeNames_mk (span : Span) (kind : Kind)
    (fields : Fields Node kind.layout) (flags : Flags) :
    (Node.mk span kind fields flags).completeNames =
      ((kind != .identifier || span.start != span.stop) && fields.children.all completeNames) := by
  rw [completeNames_eq]
  rfl

theorem Node.parameterBody_replace {old fresh : Option (Initial.Items Node)}
    {fs : Fields Node Kind.parameter.layout.tail} {span span' : Span} {flags flags' : Flags} :
    let before := Node.mk span .parameter (.optionalMany old fs) flags
    let after := Node.mk span' .parameter (.optionalMany fresh fs) flags'
    after.parameterBody = before.parameterBody ∧
      after.completeNames =
        ((fresh.toList.flatMap Initial.Items.values).all completeNames && before.parameterBody) := by
  refine ⟨rfl, ?_⟩
  rw [completeNames_eq]
  change ((fresh.toList.flatMap Initial.Items.values ++ fs.children).all completeNames) = _
  rw [List.all_append]
  rfl

theorem completeParameterName_eq (ctx : Initial.Context) (n : Node) :
    completeParameterName ctx n = (!ctx.flags.typeProbe || n.completeNames) := rfl

end Spec.TypeScript.Full
