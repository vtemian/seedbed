import Spec.TypeScript.Full.CheckJumpTarget

namespace Spec.TypeScript.Full.JumpCheck

def activeLabel (src : Source) (word : Name) (path : List Ancestor) : Bool :=
  (path.takeWhile fun a => !a.parent.kind.callable).any fun a =>
    a.parent.kind == .labeledStatement && key src a.parent == some word

theorem active_step (src : Source) (word : Name) (a : Ancestor) (path : List Ancestor) :
    activeLabel src word (a :: path) =
      if a.parent.kind.callable then false
      else if a.parent.kind == .labeledStatement && matchesKey src (some word) a.parent
        then true else activeLabel src word path := by
  have choose (b c : Bool) : (b || c) = (if b then true else c) := by cases b <;> rfl
  cases h : a.parent.kind.callable <;>
    simp only [activeLabel, List.takeWhile_cons, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.any_nil, List.any_cons, choose] <;> rfl

def declaring (n : Node) : Bool := n.kind == .labeledStatement && !n.flags.ambient

theorem duplicate_run (env : CheckEnv) (v : Visit) :
    duplicate.run env v = if declaring v.node then
      (key env.src v.node).bind fun word =>
        if activeLabel env.src word v.path then (v.node.atRole "label").map (·.span) else none
      else none := by
  change (do
    guard (declaring v.node)
    let word ← key env.src v.node
    guard (activeLabel env.src word v.path)
    let node ← v.node.atRole "label"
    return node.span) = _
  cases declaring v.node with
  | false => rfl
  | true =>
    cases key env.src v.node with
    | none => rfl
    | some word =>
      change (do
        guard (activeLabel env.src word v.path)
        let node ← v.node.atRole "label"
        return node.span) =
          if activeLabel env.src word v.path then (v.node.atRole "label").map (·.span) else none
      cases activeLabel env.src word v.path <;> cases v.node.atRole "label" <;> rfl

end Spec.TypeScript.Full.JumpCheck
