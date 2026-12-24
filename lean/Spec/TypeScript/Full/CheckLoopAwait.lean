import Spec.TypeScript.Full.CheckLoopHead

namespace Spec.TypeScript.Full.LoopCheck

def ofLoop (n : Node) : Bool := n.kind == .forOfStatement && !n.flags.ambient

def inside (path : List Ancestor) : Bool :=
  AbruptCheck.boundary path == some .classStaticBlockDeclaration

def restricted (env : CheckEnv) (v : Visit) : Bool :=
  !v.node.flags.awaitContext && !(env.externalModule && v.topLevel)

def awaitResult (env : CheckEnv) (v : Visit) (block : Bool) : Option Span :=
  if ofLoop v.node then
    (v.node.atRole "awaitModifier").bind fun word =>
      if inside v.path == block && (block || restricted env v) then some word.span else none
  else none

private theorem static_eq (path : List Ancestor) :
    (path.find? (·.parent.kind.jumpBoundary)).any
        (fun a => a.parent.kind == .classStaticBlockDeclaration) = inside path := by
  unfold inside AbruptCheck.boundary
  cases path.find? (·.parent.kind.jumpBoundary) <;> rfl

private theorem await_run (env : CheckEnv) (v : Visit) (block : Bool) :
    (do
      guard (ofLoop v.node)
      let keyword ← v.node.atRole "awaitModifier"
      guard ((v.path.find? (·.parent.kind.jumpBoundary)).any
        (fun a => a.parent.kind == .classStaticBlockDeclaration) == block)
      guard (block || restricted env v)
      return keyword.span) = awaitResult env v block := by
  rw [static_eq, awaitResult]
  cases ofLoop v.node <;> cases v.node.atRole "awaitModifier" <;>
    cases inside v.path == block <;> cases block || restricted env v <;> rfl

theorem context_run (env : CheckEnv) (v : Visit) :
    context.run env v = awaitResult env v false := await_run env v false

theorem static_run (env : CheckEnv) (v : Visit) :
    inStatic.run env v = awaitResult env v true := await_run env v true

end Spec.TypeScript.Full.LoopCheck
