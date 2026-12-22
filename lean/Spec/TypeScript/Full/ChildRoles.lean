import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

open Initial (Items)

def Fields.childRoles {α : Type} : {layout : List Slot} → Fields α layout → List (String × α)
  | _, .nil => []
  | .child key :: _, .child x rest => (key, x) :: rest.childRoles
  | .optional key :: _, .optional x rest => x.toList.map (Prod.mk key) ++ rest.childRoles
  | .many key :: _, .many xs rest => xs.values.map (Prod.mk key) ++ rest.childRoles
  | .optionalMany key :: _, .optionalMany xs rest =>
    (xs.toList.flatMap Items.values).map (Prod.mk key) ++ rest.childRoles
  | _, .token _ _ rest | _, .optionalToken _ _ rest | _, .flag _ rest | _, .derived rest => rest.childRoles

theorem Fields.childRoles_map {α : Type} {layout : List Slot} (fs : Fields α layout) :
    fs.childRoles.map Prod.snd = fs.children := by
  induction fs <;> simp [childRoles, children, Function.comp_def, *]

def Node.childRoles : Node → List (String × Node)
  | .mk _ _ fs _ => fs.childRoles

theorem Node.childRoles_map (n : Node) : n.childRoles.map Prod.snd = n.children := by
  obtain ⟨_, _, fs, _⟩ := n
  exact fs.childRoles_map

theorem Node.role_lt {root child : Node} {key : String} (h : (key, child) ∈ root.childRoles) :
    sizeOf child < sizeOf root := by
  apply Node.child_lt
  rw [← root.childRoles_map]
  exact List.mem_map.mpr ⟨(key, child), h, rfl⟩

end Spec.TypeScript.Full
