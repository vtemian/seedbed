import Spec.TypeScript.Full.CheckAmbient
import Spec.TypeScript.Full.CheckModifier

namespace Spec.TypeScript.Full

def Node.externalSpecifier (n : Node) : Option Node := do
  if n.kind == .importEqualsDeclaration then
    let ref ← n.atRole "moduleReference"
    guard (ref.kind == .externalModuleReference)
    ref.atRole "expression"
  else
    guard (n.kind == .importDeclaration || n.kind == .exportDeclaration)
    n.atRole "moduleSpecifier"

private def augmentation (env : CheckEnv) : List Ancestor → Bool
  | [file] => file.parent.kind == .sourceFile && env.externalModule
  | [block, outer, file] =>
    block.parent.kind == .moduleBlock && outer.parent.ambientModule &&
      file.parent.kind == .sourceFile && !env.externalModule
  | _ => false

private def separatorOrEnd : List Nat → Bool
  | [] | 47 :: _ | 92 :: _ => true
  | _ => false

private def relativeName : List Nat → Bool
  | 46 :: 46 :: tail | 46 :: tail => separatorOrEnd tail
  | 47 :: _ | 92 :: _ => true
  | letter :: 58 :: tail =>
    ((65 ≤ letter && letter ≤ 90) || (97 ≤ letter && letter ≤ 122)) && separatorOrEnd tail
  | _ => false

private def moduleNameIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .ambient_module_check × Span) := do
  let n := v.node
  if n.hasModifier .exportKeyword then
    return (⟨"exported", by decide⟩, ← env.firstToken n)
  let name ← n.atRole "name"
  let aug := augmentation env v.path
  if n.flags.globalAugmentation then
    if !n.flags.ambient then return (⟨"global", by decide⟩, name.span)
    guard (!aug)
    return (⟨"augmentation", by decide⟩, name.span)
  if !n.flags.ambient then return (⟨"quoted", by decide⟩, name.span)
  guard (!aug)
  let value := (← replayStringLiteral env.src name.span).value
  if value.count 42 > 1 then return (⟨"pattern", by decide⟩, name.span)
  if (← v.path.head?).parent.kind != .sourceFile then return (⟨"nested", by decide⟩, name.span)
  guard (relativeName value)
  return (⟨"relative", by decide⟩, name.span)

private def ambientModuleIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .ambient_module_check × Span) := do
  let n := v.node
  if n.ambientModule then return ← moduleNameIssue env v
  let block :: owner :: rest := v.path | none
  guard (block.parent.kind == .moduleBlock && owner.parent.ambientModule)
  if augmentation env rest then
    guard owner.parent.flags.globalAugmentation
    if n.kind == .exportDeclaration || n.kind == .exportAssignment then
      return (⟨"augmentation_export", by decide⟩, ← env.firstToken n)
    guard (n.kind == .importDeclaration || n.externalSpecifier.isSome)
    return (⟨"augmentation_import", by decide⟩, ← env.firstToken n)
  let spec ← n.externalSpecifier
  guard (spec.kind == .stringLiteral && relativeName (← replayStringLiteral env.src spec.span).value)
  return (⟨"relative_reference", by decide⟩, n.span)

def ambientModuleChecks : List SyntaxCheck :=
  [.fromChoice ambientModuleIssue rfl ⟨"quoted", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"global", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"augmentation", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"relative", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"nested", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"exported", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"pattern", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"relative_reference", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"augmentation_import", by decide⟩,
   .fromChoice ambientModuleIssue rfl ⟨"augmentation_export", by decide⟩]

private def ambientModuleResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (ambientModuleChecks)).map fun i => i.alternative.val).getD "pass"

example : ambientModuleResult "module 'x'{}" =
    some "quoted" := by decide +kernel
example : ambientModuleResult "export {};global{}" =
    some "global" := by decide +kernel
example : ambientModuleResult "declare global{}" =
    some "augmentation" := by decide +kernel
example : ambientModuleResult "export {};declare global{}" =
    some "pass" := by decide +kernel
example : ambientModuleResult "declare module './x'{}" =
    some "relative" := by decide +kernel
example : ambientModuleResult "declare module 'C:/x'{}" =
    some "relative" := by decide +kernel
example : ambientModuleResult "declare module 'C:x'{}" =
    some "pass" := by decide +kernel
example : ambientModuleResult "declare namespace N{module 'x'{}}" =
    some "nested" := by decide +kernel
example : ambientModuleResult "export declare module 'x'{}" =
    some "exported" := by decide +kernel
example : ambientModuleResult "declare module '*a\\x2a'{}" =
    some "pattern" := by decide +kernel
example : ambientModuleResult "declare module 'm'{import './x';}" =
    some "relative_reference" := by decide +kernel
example : ambientModuleResult "declare module 'm'{module './x'{}}" =
    some "pass" := by decide +kernel
example : ambientModuleResult "export {};declare global{import 'm';}" =
    some "augmentation_import" := by decide +kernel
example : ambientModuleResult "export {};declare global{export {};}" =
    some "augmentation_export" := by decide +kernel
example : ambientModuleResult "export {};declare global{import X=A.B;}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
