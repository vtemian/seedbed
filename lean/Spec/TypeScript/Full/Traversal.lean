import Spec.TypeScript.Full.Tree

namespace Spec.TypeScript.Full

open Initial (Items)

def Fields.children {α : Type} : {layout : List Slot} → Fields α layout → List α
  | _, .nil => []
  | _, .child x rest => x :: rest.children
  | _, .optional x rest => x.toList ++ rest.children
  | _, .many xs rest => xs.values ++ rest.children
  | _, .optionalMany xs rest => xs.toList.flatMap Items.values ++ rest.children
  | _, .token _ _ rest | _, .optionalToken _ _ rest | _, .flag _ rest | _, .derived rest => rest.children

private theorem item_lt {α : Type} [SizeOf α] {x : α} {xs : Items α} (h : x ∈ xs.values) :
    sizeOf x < sizeOf xs := by
  cases xs
  apply Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem h)
  simp
  grind

theorem Fields.child_lt {α : Type} [SizeOf α] {layout : List Slot} {fs : Fields α layout} {x : α}
    (h : x ∈ fs.children) : sizeOf x < sizeOf fs := by
  induction fs with
  | nil => cases h
  | child y rest ih =>
    rw [Fields.child.sizeOf_spec]
    rcases List.mem_cons.mp h with rfl | hm <;> grind
  | optional y rest ih =>
    rw [Fields.optional.sizeOf_spec]
    rcases List.mem_append.mp h with hm | hm
    · cases y <;> simp at hm
      subst x
      rw [Option.some.sizeOf_spec]
      grind
    · grind
  | many xs rest ih =>
    rw [Fields.many.sizeOf_spec]
    rcases List.mem_append.mp h with hm | hm
    · have hh := item_lt hm
      grind
    · grind
  | optionalMany xs rest ih =>
    rw [Fields.optionalMany.sizeOf_spec]
    rcases List.mem_append.mp h with hm | hm
    · cases xs <;> simp at hm
      rw [Option.some.sizeOf_spec]
      have hh := item_lt hm
      grind
    · grind
  | token _ _ rest ih | optionalToken _ _ rest ih | flag _ rest ih | derived rest ih =>
    exact Nat.lt_of_lt_of_le (ih h) (by simp)

def Node.children : Node → List Node
  | .mk _ _ fs _ => fs.children

theorem Node.child_lt {root child : Node} (h : child ∈ root.children) :
    sizeOf child < sizeOf root := by
  obtain ⟨_, _, fs, _⟩ := root
  apply Nat.lt_of_lt_of_le (Fields.child_lt (fs := fs) h)
  rw [Node.mk.sizeOf_spec]
  grind

def Node.preorder (root : Node) : List Node :=
  root :: root.children.attach.flatMap (fun x => x.val.preorder)
termination_by sizeOf root
decreasing_by exact Node.child_lt x.property

theorem Node.preorder_eq (root : Node) :
    root.preorder = root :: root.children.flatMap Node.preorder := by
  rw [preorder, ← List.flatMap_map Subtype.val Node.preorder]
  simp

end Spec.TypeScript.Full
