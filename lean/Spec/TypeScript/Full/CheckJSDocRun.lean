import Spec.TypeScript.Full.CheckJSDocRank

namespace Spec.TypeScript.Full.JSDocCheck

inductive Route
  | docs
  | mark
  | dotted
  | other

def route : Kind → Route
  | .jSDocAllType | .jSDocUnknownType | .jSDocFunctionType | .jSDocVariadicType => .docs
  | .jSDocNullableType | .jSDocNonNullableType => .mark
  | .typeReference => .dotted
  | _ => .other

def results (env : CheckEnv) (v : Visit) : List SyntaxIssue :=
  entries.filterMap (SyntaxCheck.issue env v)

theorem document (env : CheckEnv) (v : Visit) (on : route v.node.kind = .docs) :
    results env v = [docIssue v.node.span] := by
  obtain ⟨⟨s,k,fs,f⟩, path⟩ := v
  change route k = .docs at on
  cases k <;> first | contradiction | rfl

theorem off (env : CheckEnv) (v : Visit) (on : route v.node.kind = .other) :
    results env v = [] := by
  obtain ⟨⟨s,k,fs,f⟩, path⟩ := v
  change route k = .other at on
  cases k <;> first | rfl | contradiction

theorem operator (env : CheckEnv) (v : Visit) (on : route v.node.kind = .mark) :
    ∃ b, (CheckView.fields v.node)[1]? = some ⟨"postfix", .flag b⟩ ∧
      results env v = [markIssue b v.node.span] := by
  obtain ⟨⟨s,k,fs,f⟩, path⟩ := v
  change route k = .mark at on
  have kinds : k = .jSDocNullableType ∨ k = .jSDocNonNullableType := by
    cases k <;> first | contradiction | simp
  rcases kinds with rfl | rfl <;>
    cases fs with
    | child _ more =>
      cases more with
      | flag b last =>
        cases last
        refine ⟨b, rfl, ?_⟩
        cases b <;> rfl

def scanDot (env : CheckEnv) (pos : Nat) : List SyntaxIssue :=
  match Initial.scan env.src pos .normal env.kind.mode with
  | .ok t => if t.kind == .dot then [dotIssue t.span] else []
  | .error _ => []

private theorem reference_results (env : CheckEnv) (s : Span) (head : Node)
    (args : Initial.Items Node) (f : Flags) (path : List Ancestor) :
    let n := Node.mk s .typeReference (.child head (.optionalMany (some args) .nil)) f
    results env ⟨n, path⟩ = scanDot env head.span.stop := by
  intro n
  let v : Visit := ⟨n, path⟩
  have hd : SyntaxCheck.issue env v (docs, 324) = none := rfl
  have hp : SyntaxCheck.issue env v (pre, 325) = none := rfl
  have hq : SyntaxCheck.issue env v (post, 326) = none := rfl
  have hr : SyntaxCheck.issue env v (dot, 327) =
      (dottedTypeArguments env.src env.kind.mode n).map dotIssue := rfl
  change results env v = _
  simp only [results, entries, List.filterMap_cons, List.filterMap_nil, hd, hp, hq, hr]
  have read : dottedTypeArguments env.src env.kind.mode n =
      match Initial.scan env.src head.span.stop .normal env.kind.mode with
      | .ok t => if t.kind == .dot then some t.span else none
      | .error _ => none := rfl
  rw [read, scanDot]
  cases Initial.scan env.src head.span.stop .normal env.kind.mode with
  | error => rfl
  | ok t =>
    dsimp only
    cases t.kind == .dot <;> rfl

theorem reference (env : CheckEnv) (v : Visit) (on : route v.node.kind = .dotted) :
    ∃ head, v.node.kind = .typeReference ∧ v.node.atRole "typeName" = some head ∧
      results env v = if (v.node.itemsAt "typeArguments").isSome then
        scanDot env head.span.stop else [] := by
  obtain ⟨⟨s,k,fs,f⟩, path⟩ := v
  change route k = .dotted at on
  have eq : k = .typeReference := by cases k <;> first | contradiction | rfl
  subst k
  cases fs with
  | child head more =>
    cases more with
    | optionalMany args last =>
      cases last
      refine ⟨head, rfl, rfl, ?_⟩
      cases args with
      | none => rfl
      | some a => exact reference_results env s head a f path

end Spec.TypeScript.Full.JSDocCheck
