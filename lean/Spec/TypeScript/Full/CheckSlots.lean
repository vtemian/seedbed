import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full.CheckView

inductive Payload where
  | one (child : Option Node)
  | many (items : Option (Initial.Items Node))
  | token (kind : Option TokenKind)
  | flag (value : Bool)
  | derived (recipe : Derived)

structure Cell where
  role : String
  value : Payload

def slots : {layout : List Slot} → Fields Node layout → List Cell
  | _, .nil => []
  | .child r :: _, .child x rest => ⟨r, .one (some x)⟩ :: slots rest
  | .optional r :: _, .optional x rest => ⟨r, .one x⟩ :: slots rest
  | .many r :: _, .many xs rest => ⟨r, .many (some xs)⟩ :: slots rest
  | .optionalMany r :: _, .optionalMany xs rest => ⟨r, .many xs⟩ :: slots rest
  | .token r _ :: _, .token k _ rest => ⟨r, .token (some k)⟩ :: slots rest
  | .optionalToken r _ :: _, .optionalToken k _ rest => ⟨r, .token k⟩ :: slots rest
  | .flag r :: _, .flag b rest => ⟨r, .flag b⟩ :: slots rest
  | .derived r v :: _, .derived rest => ⟨r, .derived v⟩ :: slots rest

def fields : Node → List Cell
  | .mk _ _ fs _ => slots fs

def Payload.children : Payload → List Node
  | .one n => n.toList
  | .many xs => xs.toList.flatMap Initial.Items.values
  | .token _ | .flag _ | .derived _ => []

def Cell.edges (c : Cell) : List (String × Node) :=
  c.value.children.map (Prod.mk c.role)

def Cell.items : Cell → Option (Initial.Items Node)
  | ⟨_, .many xs⟩ => xs
  | _ => none

def field (n : Node) (role : String) : Option Cell :=
  (fields n).find? fun c => c.role == role

theorem roles {layout : List Slot} (fs : Fields Node layout) :
    (slots fs).map Cell.role = layout.map Slot.name := by
  induction fs <;> simp only [slots, Slot.name, List.map_cons, List.map_nil, *]

theorem fields_roles (n : Node) :
    (fields n).map Cell.role = n.kind.layout.map Slot.name := by
  cases n
  exact roles _

theorem unique (n : Node) : ((fields n).map Cell.role).Nodup := by
  rw [fields_roles]
  exact n.kind.distinct

theorem small (n : Node) : (fields n).length ≤ 32 := by
  have length := congrArg List.length (fields_roles n)
  simp only [List.length_map] at length
  rw [length]
  cases n.kind <;> decide +kernel

theorem order {layout : List Slot} (fs : Fields Node layout) :
    (slots fs).flatMap Cell.edges = fs.childRoles := by
  induction fs <;> simp [slots, Cell.edges, Payload.children, Fields.childRoles, *]

theorem fields_order (n : Node) :
    (fields n).flatMap Cell.edges = n.childRoles := by
  cases n
  exact order _

theorem children_at (n : Node) (r : String) :
    ((fields n).flatMap Cell.edges).filterMap (fun x => if x.1 == r then some x.2 else none) =
      n.childrenAt r := by
  rw [fields_order]
  rfl

theorem first_at (n : Node) (r : String) :
    (((fields n).flatMap Cell.edges).find? (fun x => x.1 == r)).map Prod.snd = n.atRole r := by
  rw [fields_order]
  rfl

def lists (r : String) : List Cell → Option (Initial.Items Node)
  | [] => none
  | ⟨key, .many xs⟩ :: rest => if key == r then xs else lists r rest
  | _ :: rest => lists r rest

theorem lists_fields {layout : List Slot} (fs : Fields Node layout) (r : String) :
    lists r (slots fs) = fs.itemsAt r := by
  induction fs <;> simp only [lists, slots, Fields.itemsAt, *]

theorem items_at (n : Node) (r : String) :
    lists r (fields n) = n.itemsAt r := by
  cases n
  exact lists_fields _ _

end Spec.TypeScript.Full.CheckView
