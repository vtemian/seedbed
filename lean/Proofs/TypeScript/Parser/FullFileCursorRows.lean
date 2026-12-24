import Proofs.TypeScript.Parser.FullFileRelation
import Spec.TypeScript.Full.FileSelectRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_cursor

open Spec.TypeScript

structure Rows {kind : Spec.TypeScript.FileKind} (src : Source) (s : full.Parser)
    (ids : List file.FirstElement) (flags : List Bool) (i : Nat)
    (es : Full.FirstRows src kind) : Prop where
  size : ids.length = flags.length
  bound : i ≤ ids.length
  entries : file.Entries src s (ids.drop i) es
  marks : flags.drop i = es.map (fun x => x.mark.candidate)

inductive Valid {kind : Spec.TypeScript.FileKind} (src : Source) (s : full.Parser)
    (ids : List file.FirstElement) (flags : List Bool) :
    Cursor → Full.FileCursor src kind → Prop where
  | done : Valid src s ids flags .Done .done
  | retain {i : Usize} {x : Full.FirstElement src kind} {xs} :
      Rows src s ids flags i.val (x :: xs) → Valid src s ids flags (.Retain i) (.retain x xs)
  | reparse {i : Usize} {xs : Full.FirstRows src kind} :
      Rows src s ids flags i.val xs → Valid src s ids flags (.Reparse i) (.reparse xs)

variable {src : Source} {kind : Spec.TypeScript.FileKind} {s : full.Parser}
  {ids : List file.FirstElement} {flags : List Bool} {i : Nat}
  {es : Full.FirstRows src kind} {e : Full.FirstElement src kind}

theorem Rows.first (entries : file.Entries src s ids es)
    (marks : flags = es.map (fun x => x.mark.candidate)) :
    Rows src s ids flags 0 es := by
  refine ⟨?_, Nat.zero_le _, entries, marks⟩
  rw [marks, List.length_map]
  clear marks
  induction entries with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Rows.end_index (h : Rows src s ids flags i ([] : Full.FirstRows src kind)) :
    i = flags.length := by
  have eq := congrArg List.length h.marks
  simp only [List.length_drop, List.map_nil, List.length_nil] at eq
  exact Nat.le_antisymm (Nat.le_trans h.bound h.size.le) (Nat.sub_eq_zero_iff_le.mp eq)

theorem Rows.inside (h : Rows src s ids flags i (e :: es)) : i < flags.length := by
  by_contra out
  have bad := h.marks
  rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt out), List.map_cons] at bad
  cases bad

theorem Rows.flag (h : Rows src s ids flags i (e :: es)) :
    flags[i]'h.inside = e.mark.candidate := by
  have eq := h.marks
  rw [List.drop_eq_getElem_cons h.inside, List.map_cons] at eq
  exact (List.cons.inj eq).1

theorem Rows.index (h : Rows src s ids flags i (e :: es)) : i < ids.length :=
  by rw [h.size]; exact h.inside

theorem Rows.head (h : Rows src s ids flags i (e :: es)) :
    file.FirstElement.Valid src s (ids[i]'h.index) e := by
  have rows := h.entries
  rw [List.drop_eq_getElem_cons h.index] at rows
  cases rows with
  | cons valid => exact valid

theorem Rows.next (h : Rows src s ids flags i (e :: es)) :
    Rows src s ids flags (i + 1) es := by
  have rows := h.entries
  have marks := h.marks
  rw [List.drop_eq_getElem_cons h.index] at rows
  rw [List.drop_eq_getElem_cons h.inside, List.map_cons] at marks
  cases rows with
  | cons _ rest => exact ⟨h.size, h.index, rest, (List.cons.inj marks).2⟩

end seedbed_typescript.parser.full.file_cursor
