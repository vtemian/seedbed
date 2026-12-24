import Proofs.TypeScript.Parser.FullFileCursorRows
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_cursor

open Spec.TypeScript

variable {src : Source} {kind : Spec.TypeScript.FileKind} {s : full.Parser}
  {ids : List file.FirstElement} {flags : Slice Bool} {i : Usize}
  {es : Full.FirstRows src kind} {e : Full.FirstElement src kind}

private theorem targets_spec (h : Rows src s ids flags.val i.val es) :
    targets flags i ⦃ k => Rows src s ids flags.val k.val
      (es.dropWhile fun x => x.mark.candidate) ⦄ := by
  induction es generalizing i with
  | nil =>
    have hi := h.end_index
    unfold targets targets_loop
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact h
  | cons e tail ih =>
    have hi := h.inside
    unfold targets targets_loop
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨hit, eq⟩
    rw [eq, h.flag]
    cases flag : e.mark.candidate
    · simp [List.dropWhile, flag, WP.spec_ok]
      exact h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      step as ⟨j, hj⟩
      have rest : Rows src s ids flags.val j.val tail := by rw [hj]; exact h.next
      simpa only [targets, List.dropWhile, flag, ↓reduceIte] using ih rest

theorem begin_spec (regular : kind.ambient = false) (h : Rows src s ids flags.val i.val es) :
    begin flags i ⦃ cursor => Valid src s ids flags.val cursor
      (Initial.AwaitCursor.beginFile Full.FirstElement.mark kind true es) ⦄ := by
  rw [begin]
  cases es with
  | nil =>
    have hi := h.end_index
    rw [ite_eq_left (by scalar_tac), WP.spec_ok]
    exact .done
  | cons e tail =>
    have hi := h.inside
    rw [ite_eq_right (by scalar_tac)]
    step as ⟨hit, eq⟩
    rw [eq, h.flag, Initial.AwaitCursor.beginFile]
    cases flag : e.mark.candidate
    · simp only [FileKind.reparseAwait, regular, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact .retain h
    · simp only [FileKind.reparseAwait, regular, Bool.not_false, Bool.and_true, ↓reduceIte]
      step as ⟨j, hj⟩
      have rest : Rows src s ids flags.val j.val tail := by rw [hj]; exact h.next
      apply WP.spec_bind (targets_spec rest)
      intro k ok
      rw [WP.spec_ok]
      exact .reparse ok

theorem advance_spec {entries : Slice file.FirstElement} {previous : Cursor}
    {cursor : Full.FileCursor src kind} (regular : kind.ambient = false)
    (h : Valid src s entries.val flags.val previous cursor) (stop : Usize) :
    advance entries flags previous stop ⦃ k =>
      Valid src s entries.val flags.val k (Full.nextCursor true cursor stop.val) ⦄ := by
  rw [advance]
  cases h with
  | done =>
    rw [WP.spec_ok]
    exact .done
  | @retain i x xs rows =>
    have hi := rows.inside
    step as ⟨j, hj⟩
    exact begin_spec regular (i := j) (flags := flags)
      (by rw [hj]; exact rows.next)
  | @reparse i xs rows =>
    cases xs with
    | nil =>
      have hi := rows.end_index.trans rows.size.symm
      rw [ite_eq_left (by scalar_tac), WP.spec_ok]
      exact .reparse rows
    | cons x tail =>
      have hi := rows.index
      rw [ite_eq_right (by scalar_tac)]
      step as ⟨entry, he⟩
      subst entry
      rw [Full.nextCursor, Initial.AwaitCursor.advance, Full.FirstElement.mark_start,
        rows.head.start]
      by_cases same : stop.val = entries.val[i.val].start.val
      · rw [ite_eq_left (by scalar_tac), ite_eq_left same, WP.spec_ok]
        exact .retain rows
      rw [ite_eq_right (by scalar_tac), ite_eq_right same]
      by_cases past : stop.val > entries.val[i.val].start.val
      · rw [ite_eq_left (by scalar_tac), ite_eq_left past]
        step as ⟨j, hj⟩
        have rest : Rows src s entries.val flags.val j.val tail := by rw [hj]; exact rows.next
        apply WP.spec_bind (targets_spec rest)
        intro k good
        rw [WP.spec_ok]
        exact .reparse good
      rw [ite_eq_right (by scalar_tac), ite_eq_right past, WP.spec_ok]
      exact .reparse rows

end seedbed_typescript.parser.full.file_cursor
