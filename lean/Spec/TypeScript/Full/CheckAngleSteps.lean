import Spec.TypeScript.Full.CheckAngleList

namespace Spec.TypeScript.Full.Angles

inductive Route
  | plain | applied | call | tagged | skip

def route : Kind → Route
  | .typeReference | .typeQuery | .newExpression | .jsxOpeningElement
  | .jsxSelfClosingElement => .plain
  | .expressionWithTypeArguments => .applied
  | .callExpression => .call
  | .taggedTemplateExpression => .tagged
  | _ => .skip

def callable (src : Source) : Node → Bool
  | .mk _ .importKeyword _ _ => false
  | .mk _ .metaProperty (.token .kwImport _ (.child key .nil)) _ =>
    !key.identifierIs src "defer"
  | _ => true

theorem call_kind (src : Source) (n : Node) (ordinary : n.kind ≠ .metaProperty) :
    callable src n = !(n.kind == .importKeyword) := by
  obtain ⟨s, k, fs, flags⟩ := n
  change k ≠ .metaProperty at ordinary
  cases k <;> first | contradiction | rfl

theorem arguments_eq (src : Source) (n : Node) :
    checksArguments src n =
      match route n.kind with
      | .plain => true
      | .applied => !(n.atRole "expression").any (·.kind == .importKeyword)
      | .call => ((n.atRole "expression").map (callable src)).getD true
      | .tagged => !n.flags.optionalChain && !n.hasRole "questionDotToken"
      | .skip => false := by
  rw [checksArguments]
  cases n.kind <;> try rfl
  change (match n.atRole "expression" with
        | some (.mk _ .importKeyword _ _) => false
        | some (.mk _ .metaProperty (.token .kwImport _ (.child key .nil)) _) =>
          !key.identifierIs src "defer"
        | _ => true) = _
  cases n.atRole "expression" with
  | none => rfl
  | some e =>
    obtain ⟨span, k, payload, flags⟩ := e
    cases k <;> try rfl
    cases payload with
    | token t h rest =>
      cases rest with
      | child key final =>
        cases final
        cases t <;> rfl

abbrev Answer := Option (Alternative .angle_list × Span)

def diagnose (env : CheckEnv) (params : Bool) (xs : Initial.Items Node) : Answer := do
  if !params && xs.trailingComma then
    return (⟨"trailing_arguments", by decide⟩, ⟨xs.span.stop - 1, xs.span.stop⟩)
  let span ← emptyAngles env xs
  if params then return (⟨"empty_parameters", by decide⟩, span)
  return (⟨"empty_arguments", by decide⟩, span)

theorem classifier (env : CheckEnv) (v : Visit) :
    angleIssue env v =
      if v.node.kind.classLike || v.node.kind.signature then
        (v.node.itemsAt "typeParameters").bind (diagnose env true)
      else if checksArguments env.src v.node then
        (v.node.itemsAt "typeArguments").bind (diagnose env false)
      else none := by
  rw [angleIssue]
  split
  · cases v.node.itemsAt "typeParameters" <;> rfl
  · cases checksArguments env.src v.node with
    | false => rfl
    | true =>
      cases v.node.itemsAt "typeArguments" with
      | none => rfl
      | some xs =>
        simp only [diagnose, Option.bind_eq_bind, Option.bind_some, Bool.not_false, Bool.true_and,
          show guard True = some () from rfl]
        cases xs.trailingComma <;> rfl

end Spec.TypeScript.Full.Angles
