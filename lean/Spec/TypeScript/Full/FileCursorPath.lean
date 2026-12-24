import Spec.TypeScript.Full.FirstPassRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {kind : FileKind} {pos stop : Nat} {xs : List (FirstElement src kind)}
  {e : FirstElement src kind} {cursor : FileCursor src kind}

theorem FirstElement.mark_start (item : FirstElement src kind) : item.mark.start = item.item.start := by
  unfold FirstElement.mark
  cases item.diagnostic <;> rfl

inductive FirstPath (src : Source) (kind : FileKind) : Nat → List (FirstElement src kind) → Prop where
  | finish {p t} : scan src p .normal kind.mode = .ok t → t.kind = .eof → FirstPath src kind p []
  | cons {p t} {x : FirstElement src kind} {xs} : scan src p .normal kind.mode = .ok t → t.kind ≠ .eof →
      x.item.start = p → FirstPath src kind x.item.stop xs → FirstPath src kind p (x :: xs)

theorem firstPath_of_success (hp : pos ≤ src.length)
    (ok : firstPass src kind pos hp = .ok xs) : FirstPath src kind pos xs := by
  induction xs generalizing pos with
  | nil =>
    rw [firstPass] at ok
    cases hs : scan src pos .normal kind.mode with
    | error => rw [hs] at ok; cases ok
    | ok t =>
      by_cases endFile : t.kind = .eof
      · exact .finish hs endFile
      simp only [hs, ite_eq_right (show ¬(t.kind == .eof) = true from
        fun h => endFile (eq_of_beq h))] at ok
      split at ok
      · cases ok
      split at ok <;> cases ok
  | cons x rest ih =>
    rw [firstPass] at ok
    cases hs : scan src pos .normal kind.mode with
    | error => rw [hs] at ok; cases ok
    | ok t =>
      by_cases endFile : t.kind = .eof
      · simp [hs, endFile] at ok
      simp only [hs, ite_eq_right (show ¬(t.kind == .eof) = true from
        fun h => endFile (eq_of_beq h))] at ok
      cases he : firstElement kind pos hp with
      | error => rw [he] at ok; cases ok
      | ok item =>
        simp only [he] at ok
        cases hr : firstPass src kind item.val.item.stop item.val.item.progress.2 with
        | error => rw [hr] at ok; cases ok
        | ok ys =>
          rw [hr] at ok
          cases ok
          exact .cons hs endFile item.property (ih item.val.item.progress.2 hr)

def Following (xs : List (FirstElement src kind)) : Prop :=
  ∃ q, FirstPath src kind q xs

def Aligned (pos : Nat) : FileCursor src kind → Prop
  | .done => FirstPath src kind pos []
  | .retain x rest => FirstPath src kind pos (x :: rest)
  | .reparse targets => Following targets

theorem Following.skip (h : Following (e :: xs)) :
    Following (xs.dropWhile fun x => x.mark.candidate) := by
  induction xs generalizing e with
  | nil =>
    obtain ⟨_, path⟩ := h
    cases path with
    | cons _ _ _ rest => exact ⟨_, rest⟩
  | cons x rest ih =>
    obtain ⟨_, path⟩ := h
    cases path with
    | cons _ _ _ after =>
      cases hx : x.mark.candidate
      · simpa [List.dropWhile, hx] using (show Following (x :: rest) from ⟨_, after⟩)
      · simpa [List.dropWhile, hx] using ih (e := x) ⟨_, after⟩

theorem FirstPath.begin_aligned (h : FirstPath src kind pos xs) (again : Bool) :
    Aligned pos (AwaitCursor.beginFile FirstElement.mark kind again xs) := by
  cases xs with
  | nil => exact h
  | cons x rest =>
    rw [AwaitCursor.beginFile]
    split
    · exact Following.skip ⟨_, h⟩
    · exact h

theorem Aligned.advance (h : Aligned pos cursor) {item : FileElement src kind}
    {again : Bool} (picked : Pick again cursor item) :
    Aligned item.stop (nextCursor again cursor item.stop) := by
  cases picked with
  | keep =>
    cases h with
    | cons _ _ _ rest => exact rest.begin_aligned _
  | @replace _ targets active regular pass =>
    cases targets with
    | nil => exact h
    | cons x rest =>
      change Following (x :: rest) at h
      rw [nextCursor, AwaitCursor.advance]
      split
      · rename_i same
        rw [FirstElement.mark_start] at same
        obtain ⟨_, path⟩ := h
        cases path with
        | cons hs ne start next =>
          rw [same, start]
          exact .cons hs ne start next
      split
      · exact h.skip
      · exact h

end Spec.TypeScript.Full
