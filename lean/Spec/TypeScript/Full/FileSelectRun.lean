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
  rw [selectionRows, selectPass]
  simp only [hs, dite_eq_left endFile]

theorem selection_lexical {err : Diagnostic} (hs : scan src pos .normal kind.mode = .error err) :
    selectionRows again pos hp (cursor : FileCursor src kind) = .error (.lexical err) := by
  rw [selectionRows, selectPass]
  simp only [hs]

theorem selection_retain (hs : scan src pos .normal kind.mode = .ok t)
    (ne : t.kind ≠ .eof) (start : e.item.start = pos) :
    selectionRows again pos hp (.retain e xs) =
      match e.diagnostic with
      | some why => .error (atToken t why)
      | none => addSelection e.item (selectionRows again e.item.stop e.item.progress.2
          (nextCursor again (.retain e xs) e.item.stop)) := by
  rw [selectionRows, selectPass]
  simp only [hs, dite_eq_right ne, selectElement]
  cases hd : e.diagnostic with
  | some => simp only [hd]
  | none =>
    simp only [hd, dite_eq_left start, selectionRows]
    cases selectPass again e.item.stop e.item.progress.2
      (nextCursor again (.retain e xs) e.item.stop) <;> rfl

theorem selection_retry_fail {why : Failure} (regular : kind.ambient = false)
    (hs : scan src pos .normal kind.mode = .ok t) (ne : t.kind ≠ .eof)
    (miss : elementReply src kind .reparse pos = .fail why) :
    selectionRows true pos hp (.reparse xs) = .error (atToken t why) := by
  rw [selectionRows, selectPass]
  simp [hs, ne, selectElement, regular, readElement, miss]

theorem selection_retry_hit (regular : kind.ambient = false)
    (hs : scan src pos .normal kind.mode = .ok t) (ne : t.kind ≠ .eof)
    (item : FileElement src kind) (start : item.start = pos) (pass : item.pass = .reparse) :
    selectionRows true pos hp (.reparse xs) =
      addSelection item (selectionRows true item.stop item.progress.2
        (nextCursor true (.reparse xs) item.stop)) := by
  subst pos
  cases item with
  | mk start stop stage node tr bound parsed =>
    change stage = .reparse at pass
    subst stage
    rw [selectionRows, selectPass]
    simp only [hs, dite_eq_right ne, selectElement, dite_eq_left
      (show true = true ∧ kind.ambient = false from ⟨rfl, regular⟩),
      readElement, parsed, selectionRows]
    cases selectPass true stop _ (nextCursor true (.reparse xs) stop) <;> rfl

end Spec.TypeScript.Full
