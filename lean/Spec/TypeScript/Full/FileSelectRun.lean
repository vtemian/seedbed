import Spec.TypeScript.Full.FileCursorPath

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {kind : FileKind}

abbrev PickedFile (src : Source) (kind : FileKind) :=
  List (FileElement src kind) × Nat × Token

def selectionRows (again : Bool) (pos : Nat) (hp : pos ≤ src.length)
    (cursor : FileCursor src kind) : Except Failure (PickedFile src kind) :=
  match selectPass again pos hp cursor with
  | .error why => .error why
  | .ok items => .ok (items.items, items.stop, items.eof)

def addSelection (e : FileElement src kind) :
    Except Failure (PickedFile src kind) → Except Failure (PickedFile src kind)
  | .error why => .error why
  | .ok (items, stop, eof) => .ok (e :: items, stop, eof)

variable {pos : Nat} {xs : List (FirstElement src kind)}
  {e : FirstElement src kind} {cursor : FileCursor src kind} {t : Token}
  {hp : pos ≤ src.length} {again : Bool}

theorem selection_eof (hs : scan src pos .normal kind.mode = .ok t) (endFile : t.kind = .eof) :
    selectionRows again pos hp (cursor : FileCursor src kind) = .ok ([], pos, t) := by
  rw [selectionRows]
  generalize he : selectPass again pos hp cursor = result
  rw [selectPass] at he
  split at he
  · rename_i h
    rw [hs] at h
    contradiction
  rename_i h
  rw [hs] at h
  cases h
  rw [dite_eq_left endFile] at he
  rw [← he]

theorem selection_lexical {err : Diagnostic} (hs : scan src pos .normal kind.mode = .error err) :
    selectionRows again pos hp (cursor : FileCursor src kind) = .error (.lexical err) := by
  rw [selectionRows]
  generalize he : selectPass again pos hp cursor = result
  rw [selectPass] at he
  split at he
  · rename_i h
    rw [hs] at h
    cases h
    rw [← he]
  rename_i h
  rw [hs] at h
  contradiction

private theorem selection_step (hs : scan src pos .normal kind.mode = .ok t)
    (ne : t.kind ≠ .eof) :
    selectionRows again pos hp (cursor : FileCursor src kind) =
      match selectElement again pos hp cursor with
      | .error why => .error (atToken t why)
      | .ok item => addSelection item.val (selectionRows again item.val.stop item.val.progress.2
          (nextCursor again cursor item.val.stop)) := by
  rw [selectionRows]
  generalize he : selectPass again pos hp cursor = result
  rw [selectPass] at he
  split at he
  · rename_i h
    rw [hs] at h
    contradiction
  rename_i h
  rw [hs] at h
  cases h
  rw [dite_eq_right ne] at he
  rw [← he]
  cases selectElement again pos hp cursor with
  | error => rfl
  | ok item =>
    simp only [selectionRows]
    cases selectPass again item.val.stop item.val.progress.2
      (nextCursor again cursor item.val.stop) <;> rfl

theorem selection_retain (hs : scan src pos .normal kind.mode = .ok t)
    (ne : t.kind ≠ .eof) (start : e.item.start = pos) :
    selectionRows again pos hp (.retain e xs) =
      match e.diagnostic with
      | some why => .error (atToken t why)
      | none => addSelection e.item (selectionRows again e.item.stop e.item.progress.2
          (nextCursor again (.retain e xs) e.item.stop)) := by
  rw [selection_step hs ne]
  generalize he : selectElement again pos hp (.retain e xs) = result
  rw [selectElement] at he
  split at he
  · rename_i h
    rw [h, ← he]
  rename_i h
  rw [dite_eq_left start] at he
  rw [h, ← he]

theorem selection_retry_fail {why : Failure} (regular : kind.ambient = false)
    (hs : scan src pos .normal kind.mode = .ok t) (ne : t.kind ≠ .eof)
    (miss : elementReply src kind .reparse pos = .fail why) :
    selectionRows true pos hp (.reparse xs) = .error (atToken t why) := by
  rw [selection_step hs ne, selectElement, dite_eq_left ⟨rfl, regular⟩]
  generalize he : readElement kind .reparse pos hp = result
  rw [readElement] at he
  split at he
  · rename_i h
    rw [miss] at h
    cases h
    rw [← he]
  rename_i h
  rw [miss] at h
  contradiction

theorem selection_retry_hit (regular : kind.ambient = false)
    (hs : scan src pos .normal kind.mode = .ok t) (ne : t.kind ≠ .eof)
    (item : FileElement src kind) (start : item.start = pos) (pass : item.pass = .reparse) :
    selectionRows true pos hp (.reparse xs) =
      addSelection item (selectionRows true item.stop item.progress.2
        (nextCursor true (.reparse xs) item.stop)) := by
  rw [selection_step hs ne, selectElement, dite_eq_left ⟨rfl, regular⟩]
  generalize he : readElement kind .reparse pos hp = result
  rw [readElement] at he
  subst pos
  cases item with
  | mk start stop stage node tr bound parsed =>
    change stage = .reparse at pass
    subst stage
    split at he
    · rename_i h
      rw [parsed] at h
      contradiction
    rename_i h
    rw [parsed] at h
    cases h
    rw [← he]

end Spec.TypeScript.Full
