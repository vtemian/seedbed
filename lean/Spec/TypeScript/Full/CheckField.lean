import Spec.TypeScript.Full.CheckAccessor
import Spec.TypeScript.Full.CheckObject
import Spec.TypeScript.Full.CheckOperator

namespace Spec.TypeScript.Full

def Node.mappedPropertyName (name : Node) : Bool :=
  name.kind == .computedPropertyName && (name.atRole "expression").any fun expr =>
    (expr.atRole "operatorToken").any (·.kind == .inKeyword)

private def fieldProblem (env : CheckEnv) (v : Visit) :
    Option (Alternative .field_check × Span) := do
  let n := v.node
  guard (n.kind == .propertyDeclaration || n.kind == .propertySignature)
  let owner := (← v.path.head?).parent.kind
  let name ← n.atRole "name"
  guard (!name.mappedPropertyName)
  if n.kind == .propertySignature then
    let span ← operandSpan env (← n.atRole "initializer")
    if owner == .interfaceDeclaration then
      return (⟨"interface_initializer", by decide⟩, span)
    guard (owner == .typeLiteral)
    return (⟨"type_initializer", by decide⟩, span)
  if owner.classLike then
    if name.kind == .stringLiteral && name.propertyKey env.src == some (Initial.ascii "constructor") then
      return (⟨"constructor_name", by decide⟩, name.span)
    if n.hasModifier .accessorKeyword then
      if let some q := n.atRole "questionToken" then
        return (⟨"optional_accessor", by decide⟩, q.span)
  let bang ← n.atRole "exclamationToken"
  if n.hasRole "initializer" then return (⟨"definite_initializer", by decide⟩, bang.span)
  if !(n.hasRole "type") then return (⟨"definite_type", by decide⟩, bang.span)
  guard (!owner.classLike || n.flags.ambient || n.hasModifier .staticKeyword ||
    n.hasModifier .abstractKeyword)
  return (⟨"definite_context", by decide⟩, bang.span)

private def abstractInitializer (_ : CheckEnv) (v : Visit) : Option Span := do
  let n := v.node
  guard (n.kind == .propertyDeclaration && n.hasModifier .abstractKeyword && n.hasRole "initializer")
  return (← n.atRole "name").span

def fieldChecks : List SyntaxCheck :=
  [.fromChoice fieldProblem rfl ⟨"constructor_name", by decide⟩,
   .fromChoice fieldProblem rfl ⟨"optional_accessor", by decide⟩,
   .fromChoice fieldProblem rfl ⟨"interface_initializer", by decide⟩,
   .fromChoice fieldProblem rfl ⟨"type_initializer", by decide⟩,
   .fromChoice fieldProblem rfl ⟨"definite_initializer", by decide⟩,
   .fromChoice fieldProblem rfl ⟨"definite_type", by decide⟩,
   .fromChoice fieldProblem rfl ⟨"definite_context", by decide⟩,
   ⟨.field_check, ⟨"abstract_initializer", by decide⟩, rfl, abstractInitializer⟩]

private def fieldResult (text : String) : Option (Option (String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (file.checkWith fieldChecks).map fun i => (i.alternative.val, i.span)

example : fieldResult "class C{'constr\\u0075ctor';}" =
    some (some ("constructor_name", ⟨8, 26⟩)) := by decide +kernel
example : fieldResult "class C{accessor x?:T;}" =
    some (some ("optional_accessor", ⟨18, 19⟩)) := by decide +kernel
example : fieldResult "interface I{x:T=1}" =
    some (some ("interface_initializer", ⟨16, 17⟩)) := by decide +kernel
example : fieldResult "type T={x:T=f()}" =
    some (some ("type_initializer", ⟨12, 15⟩)) := by decide +kernel
example : fieldResult "class C{x! =1;}" =
    some (some ("definite_initializer", ⟨9, 10⟩)) := by decide +kernel
example : fieldResult "class C{x!;}" =
    some (some ("definite_type", ⟨9, 10⟩)) := by decide +kernel
example : fieldResult "class C{static x!:T;}" =
    some (some ("definite_context", ⟨16, 17⟩)) := by decide +kernel
example : fieldResult "declare class C{x!:T;}" =
    some (some ("definite_context", ⟨17, 18⟩)) := by decide +kernel
example : fieldResult "abstract class C{abstract x=1;}" =
    some (some ("abstract_initializer", ⟨26, 27⟩)) := by decide +kernel
example : fieldResult "class C{x!:T;y?:T;accessor z=0;}" = some none := by decide +kernel
example : fieldResult "class C{['constructor']=1;}" = some none := by decide +kernel
example : fieldResult "interface I{'constructor':T}" = some none := by decide +kernel

end Spec.TypeScript.Full
