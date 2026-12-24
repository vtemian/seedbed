import Spec.TypeScript.Traversal

namespace Spec.TypeScript.Initial

inductive Event where
  | enter (node : Node)
  | leave (node : Node)
  deriving Repr

def Event.entered : Event → Option Node
  | .enter n => some n
  | .leave _ => none

def Node.events (root : Node) : List Event :=
  .enter root :: (root.kind.children.attach.flatMap (fun x => x.val.events) ++ [.leave root])
termination_by sizeOf root
decreasing_by exact Node.child_lt x.property

theorem Node.events_eq (root : Node) :
    root.events = .enter root :: (root.kind.children.flatMap Node.events ++ [.leave root]) := by
  rw [events, ← List.flatMap_map Subtype.val Node.events]
  simp

theorem Node.events_preorder (root : Node) :
    root.events.filterMap Event.entered = root.preorder := by
  induction root using events.induct with
  | case1 root ih =>
    rw [events, preorder]
    simp only [List.filterMap_cons, List.filterMap_append, List.filterMap_flatMap,
      List.filterMap_nil, Event.entered, List.append_nil, ih]

theorem Node.events_length (root : Node) :
    root.events.length = 2 * root.preorder.length := by
  induction root using events.induct with
  | case1 root ih =>
    rw [events, preorder]
    simp only [List.length_cons, List.length_append, List.length_nil, List.length_flatMap, ih]
    induction root.kind.children.attach with
    | nil => rfl
    | cons hd tl hi =>
      simp only [List.map_cons, List.sum_cons] at *
      grind

end Spec.TypeScript.Initial
