import Proofs.TypeScript.Tree.Groups
open Aeneas Aeneas.Std Aeneas.Std.Result

namespace seedbed_typescript.tree.children

def slotAt (gs : List (List NodeId)) (i : Nat) : Slot :=
  match gs with
  | [] => .End
  | ids :: _ => match ids[i]? with
    | none => .Skip
    | some id => .Child id

private theorem one_eq (id : NodeId) (i : Usize) : one id i = ok (slotAt [[id]] i.val) := by
  unfold one
  split
  · subst i
    rfl
  · dsimp only [slotAt]
    rw [List.getElem?_eq_none (by simp; scalar_tac)]

private theorem optional_eq (id : Option NodeId) (i : Usize) :
    optional id i = ok (slotAt [id.toList] i.val) := by
  cases id with
  | none => simp [optional, slotAt]
  | some x => exact one_eq x i

private theorem eq_of_spec {m : Result Slot} {v : Slot} (h : m ⦃ r => r = v ⦄) :
    m = ok v := by
  cases m <;> simp_all

private theorem many_eq (xs : Items) (i : Usize) :
    many xs i = ok (slotAt [xs.values.val] i.val) := by
  apply eq_of_spec
  unfold many slotAt
  dsimp only
  split
  · step as ⟨n, hn⟩
    rw [List.getElem?_eq_getElem (by scalar_tac), hn]
  · rw [List.getElem?_eq_none (by scalar_tac)]
    simp

private theorem arguments_eq (xs : Option Items) (i : Usize) :
    arguments xs i = ok (slotAt [xs.toList.flatMap fun v => v.values.val] i.val) := by
  cases xs with
  | none => simp [arguments, slotAt]
  | some x => simpa [arguments] using many_eq x i

theorem slot_eq (k : NodeKind) (f : U8) (i : Usize) :
    slot k f i = ok (slotAt ((groups k).drop f.val) i.val) := by
  rcases f with ⟨⟨⟨_|_|_|_|_|n, hi⟩⟩⟩ <;> cases k
  all_goals
    first
    | rfl
    | exact one_eq _ i
    | exact optional_eq _ i
    | exact many_eq _ i
    | exact arguments_eq _ i

end seedbed_typescript.tree.children
