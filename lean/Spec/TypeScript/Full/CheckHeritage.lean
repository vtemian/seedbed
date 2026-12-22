import Spec.TypeScript.Full.CheckAccessor
import Spec.TypeScript.Full.CheckOperator

namespace Spec.TypeScript.Full

def Node.entityNameExpression : Node → Bool
  | .mk _ .identifier _ _ => true
  | .mk _ .propertyAccessExpression (.child base (.optional _ (.child name .nil))) _ =>
    name.kind == .identifier && base.entityNameExpression
  | _ => false

private def clauseKeyword : Node → Option TokenKind
  | .mk _ .heritageClause (.token kw _ _) _ => some kw
  | _ => none

private def clauseIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .heritage_check × Span) := do
  let .mk span .heritageClause (.token kw _ (.many xs .nil)) _ := v.node | none
  let owner := (← v.path.head?).parent
  let prior := (owner.childrenAt "heritageClauses").takeWhile fun n => n.span.start < span.start
  let repeated := prior.any fun n => clauseKeyword n == some kw
  let keyword := Span.mk span.start xs.span.start
  if kw == .kwExtends then
    if repeated then return (⟨"repeat_extends", by decide⟩, keyword)
    if owner.kind.classLike then
      if !prior.isEmpty then return (⟨"late_extends", by decide⟩, keyword)
      if let some second := xs.values[1]? then
        let .ok t := Initial.scan env.src second.span.start .normal env.kind.mode | none
        return (⟨"multiple_bases", by decide⟩, t.span)
  else
    if owner.kind == .interfaceDeclaration then
      return (⟨"interface_implements", by decide⟩, keyword)
    if repeated then return (⟨"repeat_implements", by decide⟩, keyword)
  if xs.trailingComma then
    return (⟨"trailing_comma", by decide⟩, ⟨xs.span.stop - 1, xs.span.stop⟩)
  guard xs.values.isEmpty
  return (⟨"empty", by decide⟩, ⟨xs.span.start, xs.span.start⟩)

private def heritageIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .heritage_check × Span) := do
  let n := v.node
  if n.kind == .heritageClause then clauseIssue env v
  else
    guard (n.kind == .expressionWithTypeArguments)
    let expr ← n.atRole "expression"
    if expr.kind == .importKeyword && (n.itemsAt "typeArguments").isSome then
      return (⟨"invalid_import", by decide⟩, n.span)
    let a :: b :: _ := v.path | none
    let kw ← clauseKeyword a.parent
    guard (!expr.entityNameExpression || expr.flags.optionalChain)
    if kw == .kwImplements && b.parent.kind.classLike then
      return (⟨"implements_name", by decide⟩, ← operandSpan env expr)
    guard (kw == .kwExtends && b.parent.kind == .interfaceDeclaration)
    return (⟨"extends_name", by decide⟩, ← operandSpan env expr)

def heritageChecks : List SyntaxCheck :=
  [.fromChoice heritageIssue rfl ⟨"repeat_extends", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"late_extends", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"repeat_implements", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"interface_implements", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"multiple_bases", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"empty", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"trailing_comma", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"implements_name", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"extends_name", by decide⟩,
   .fromChoice heritageIssue rfl ⟨"invalid_import", by decide⟩]

private def heritageResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (heritageChecks)).map fun i => i.alternative.val).getD "pass"

example : heritageResult "class C extends A extends B{}" =
    some "repeat_extends" := by decide +kernel
example : heritageResult "class C implements A extends B{}" =
    some "late_extends" := by decide +kernel
example : heritageResult "class C implements A implements B{}" =
    some "repeat_implements" := by decide +kernel
example : heritageResult "interface I implements A{}" =
    some "interface_implements" := by decide +kernel
example : heritageResult "class C extends A,B{}" =
    some "multiple_bases" := by decide +kernel
example : heritageResult "class C extends {}" =
    some "empty" := by decide +kernel
example : heritageResult "interface I extends A,{}" =
    some "trailing_comma" := by decide +kernel
example : heritageResult "class C implements f(){}" =
    some "implements_name" := by decide +kernel
example : heritageResult "interface I extends x?.B{}" =
    some "extends_name" := by decide +kernel
example : heritageResult "class C extends import<T>{}" =
    some "invalid_import" := by decide +kernel
example : heritageResult "class C extends f(B) implements a.I<T>{}" =
    some "pass" := by decide +kernel
example : heritageResult "interface I extends A,B{}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
