import Spec.TypeScript.Full.CheckSlotsLookup

namespace Spec.TypeScript.Full.CheckView

theorem located_slot {n : Node} {k : Nat} {role : String}
    (position : (n.kind.layout.map Slot.name)[k]? = some role) :
    ∃ value, (fields n)[k]? = some ⟨role, value⟩ := by
  rw [← fields_roles n, List.getElem?_map] at position
  obtain ⟨⟨key, value⟩, got, rfl⟩ := Option.map_eq_some_iff.mp position
  exact ⟨value, got⟩

private theorem many_field {layout : List Slot} (fs : Fields Node layout) {k : Nat}
    {role : String} (position : layout[k]? = some (.many role)) :
    ∃ vs, (slots fs)[k]? = some ⟨role, .many (some vs)⟩ := by
  induction fs generalizing k with
  | nil => cases k <;> cases position
  | child _ _ ih | optional _ _ ih | many _ _ ih | optionalMany _ _ ih | token _ _ _ ih
  | optionalToken _ _ _ ih | flag _ _ ih | derived _ ih =>
    cases k with
    | zero => cases position <;> exact ⟨_, rfl⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at position
      rw [slots, List.getElem?_cons_succ]
      exact ih position

private theorem optional_field {layout : List Slot} (fs : Fields Node layout) {k : Nat}
    {role : String} (position : layout[k]? = some (.optionalMany role)) :
    ∃ vs, (slots fs)[k]? = some ⟨role, .many vs⟩ := by
  induction fs generalizing k with
  | nil => cases k <;> cases position
  | child _ _ ih | optional _ _ ih | many _ _ ih | optionalMany _ _ ih | token _ _ _ ih
  | optionalToken _ _ _ ih | flag _ _ ih | derived _ ih =>
    cases k with
    | zero => cases position <;> exact ⟨_, rfl⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at position
      rw [slots, List.getElem?_cons_succ]
      exact ih position

theorem many_at {n : Node} {k : Nat} {role : String}
    (position : n.kind.layout[k]? = some (.many role)) :
    ∃ vs, n.itemsAt role = some vs ∧ n.childrenAt role = vs.values := by
  obtain ⟨span, kind, fs, flags⟩ := n
  obtain ⟨vs, found⟩ := many_field fs position
  have got := lookup (n := .mk span kind fs flags) (k := k) found
  exact ⟨vs, got.2, by simpa [Payload.children] using got.1⟩

theorem optional_at {n : Node} {k : Nat} {role : String}
    (position : n.kind.layout[k]? = some (.optionalMany role)) :
    n.childrenAt role = (n.itemsAt role).toList.flatMap Initial.Items.values := by
  obtain ⟨span, kind, fs, flags⟩ := n
  obtain ⟨vs, found⟩ := optional_field fs position
  have got := lookup (n := .mk span kind fs flags) (k := k) found
  exact got.1.trans (congrArg (fun x : Option (Initial.Items Node) =>
    x.toList.flatMap Initial.Items.values) got.2.symm)

theorem no_role {n : Node} {role : String} (off : role ∉ n.kind.layout.map Slot.name) :
    n.atRole role = none := by
  rw [atRole_eq, (absence n role off).1]
  rfl

end Spec.TypeScript.Full.CheckView
