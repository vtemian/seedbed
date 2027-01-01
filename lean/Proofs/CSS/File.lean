import Proofs.CSS.Body
import Spec.CSS.File
open Aeneas Aeneas.Std Result

namespace Spec.CSS

variable {rows : List Row} {size i : Nat}

theorem File.at_end (len : rows.length = i + 2) :
    File rows size ↔ BodyPrefix rows size i ∧ boundary rows i = size ∧
      rows[i]? = some (eofRow size i) ∧ rows[i + 1]? = some (rootRow size) := by
  constructor
  · rintro ⟨j, eq, rest⟩
    cases Nat.add_right_cancel (len.symm.trans eq)
    exact rest
  · exact fun rest => ⟨i, len, rest⟩

theorem File.interpret (h : File rows size) :
    ∃ body, ∀ v, Means rows 0 rows.length v ↔ v = stylesheet size body := by
  obtain ⟨i, len, valid, _, last, root⟩ := h
  obtain ⟨body, before⟩ := valid.layout.forest valid.1
  have view : Means rows 0 rows.length (stylesheet size body) := by
    rw [len]
    exact .snoc root (Nat.zero_le _) (Nat.zero_le _) .empty
      (.snoc last (Nat.zero_le _) (Nat.le_refl _) before .empty)
  exact ⟨body, fun _ => ⟨fun other => other.unique view, fun eq => eq.symm ▸ view⟩⟩

theorem File.trailer (h : File rows size) :
    ∃ body, rows = body ++ [eofRow size body.length, rootRow size] ∧
      ∀ n ∈ body, n.kind ≠ .leaf .eof ∧ n.kind ≠ .branch .stylesheet := by
  obtain ⟨i, len, valid, _, last, root⟩ := h
  refine ⟨rows.take i, ?_, ?_⟩
  · have eq := List.take_length (l := rows)
    rw [len, List.take_add_one, root, List.take_add_one, last, List.append_assoc] at eq
    rw [List.length_take, Nat.min_eq_left valid.1]
    exact eq.symm
  · intro n mem
    obtain ⟨j, live, eq⟩ := List.mem_iff_getElem.mp mem
    have lt : j < i := Nat.lt_of_lt_of_le live (List.length_take_le _ _)
    have hit : rows[j]? = some n := by
      rw [← eq, List.getElem_take, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le lt valid.1)]
    have shape := (valid.2 _ _ lt hit).1.2.2.2
    unfold Row.Shape at shape
    cases k : n.kind <;> simp [k] at shape ⊢ <;> exact shape.1

end Spec.CSS

namespace seedbed_css.file

@[step]
theorem eof_row_spec (n : row.Row) (size i : Usize) :
    eof_row n size i ⦃ b => b = true ↔ specRow n = Spec.CSS.eofRow size.val i.val ⦄ := by
  obtain ⟨k, a, b, j⟩ := n
  cases k with
  | Leaf k =>
    cases k <;> simp [eof_row, specRow, specNodeKind, specKind, Spec.CSS.eofRow, row.usize_eq]
    split_ifs <;> simp_all
  | Branch k => simp [eof_row, specRow, specNodeKind, Spec.CSS.eofRow]

@[step]
theorem root_row_spec (n : row.Row) (size : Usize) :
    root_row n size ⦃ b => b = true ↔ specRow n = Spec.CSS.rootRow size.val ⦄ := by
  obtain ⟨k, a, b, j⟩ := n
  cases k with
  | Leaf k => simp [root_row, specRow, specNodeKind, Spec.CSS.rootRow]
  | Branch k =>
    cases k <;> simp [root_row, specRow, specNodeKind, specBranch, Spec.CSS.rootRow, row.usize_eq]
    split_ifs <;> simp_all

@[step]
theorem check_spec (rows : Slice row.Row) (size : Usize) :
    check rows size ⦃ b => b = true ↔ Spec.CSS.File (rows.val.map specRow) size.val ⦄ := by
  unfold check
  dsimp only
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨i, len, _⟩
    rw [List.length_map] at len
    scalar_tac
  step as ⟨i, hi⟩
  have len : (rows.val.map specRow).length = i.val + 2 := by rw [List.length_map]; scalar_tac
  rw [Spec.CSS.File.at_end len]
  clear len
  step as ⟨b, hb⟩
  rw [← hb]
  split
  case isFalse no => simp [no]
  next yes =>
    rw [and_iff_right yes]
    step as ⟨a, ha⟩
    rw [← ha, ← row.usize_eq]
    split
    case isFalse gap => simp [gap]
    next full =>
      rw [and_iff_right full]
      step as ⟨n, hn⟩
      rw [body.row_hit rows i n (by scalar_tac) hn, Option.some.injEq]
      step as ⟨e, he⟩
      rw [← he]
      split
      case isFalse no => simp [no]
      next eof =>
        rw [and_iff_right eof]
        step as ⟨j, hj⟩
        step as ⟨r, hr⟩
        rw [← hj, body.row_hit rows j r (by scalar_tac) hr, Option.some.injEq]
        exact root_row_spec r size

end seedbed_css.file
