import Spec.TypeScript.Full.FileSelection

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {kind : FileKind} {pass : FilePass} {pos d : Nat}
  {hp : pos ≤ src.length}

theorem completedElement (bound : pos ≤ src.length) {answer : Reply Node}
    (read : run grammar src d .statement_list_item (pass.context kind) pos = answer)
    (enough : answer ≠ .fail .exhausted) :
    elementReply src kind pass pos = answer := by
  have settled := Ranks.run_outcome (r := .statement_list_item) (ctx := pass.context kind)
    grammar_checked rfl bound d
  exact (settled.resolve_left (by rw [read]; exact enough)).symm.trans read

theorem firstElement_original {e : FileElement src kind} (start : e.start = pos)
    (which : e.pass = .first) :
    ∃ a, firstElement (src := src) kind pos hp = .ok a ∧ a.val.item = e ∧ a.val.diagnostic = none := by
  cases e with
  | mk p stop stage n tr le hit =>
    change p = pos at start
    change stage = .first at which
    subst p stage
    unfold firstElement
    split
    · rename_i h
      rw [hit] at h
      cases h
      exact ⟨_, rfl, rfl, rfl⟩
    · rename_i h
      rw [hit] at h
      contradiction

theorem firstElement_retried {why : Failure} {e : FileElement src kind}
    (failed : elementReply src kind .first pos = .fail why)
    (enabled : kind.ambient = false) (eligible : retryable why = true)
    (start : e.start = pos) (which : e.pass = .reparse) :
    ∃ a, firstElement (src := src) kind pos hp = .ok a ∧ a.val.item = e ∧ a.val.diagnostic = some why := by
  cases e with
  | mk p stop stage n tr le hit =>
    change p = pos at start
    change stage = .reparse at which
    subst p stage
    unfold firstElement
    split
    · rename_i h
      rw [failed] at h
      contradiction
    rename_i h
    rw [failed] at h
    cases h
    simp only [enabled, eligible, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      unfold readElement at h
      split at h
      · rename_i bad
        rw [hit] at bad
        contradiction
      contradiction
    rename_i h
    unfold readElement at h
    split at h
    · contradiction
    rename_i yes
    rw [hit] at yes
    cases yes
    cases h
    exact ⟨_, rfl, rfl, rfl⟩

theorem firstElement_failed {why : Failure}
    (failed : elementReply src kind .first pos = .fail why)
    (hr : kind.ambient = true ∨ ∃ e, elementReply src kind .reparse pos = .fail e) :
    firstElement (src := src) kind pos hp = .error why := by
  unfold firstElement
  split
  · rename_i h
    rw [failed] at h
    contradiction
  rename_i h
  rw [failed] at h
  cases h
  split
  · rfl
  next allowed =>
    rcases hr with yes | ⟨e, he⟩
    · simp [yes] at allowed
    split
    · rfl
    rename_i bad
    unfold readElement at bad
    split at bad
    · contradiction
    rename_i hit
    rw [he] at hit
    contradiction

abbrev FirstRows (src : Source) (kind : FileKind) := List (FirstElement src kind)

def firstAppend (doneRows : FirstRows src kind) (prior : Option Failure) :
    Except Failure (FirstRows src kind) → Except Failure (FirstRows src kind)
  | .error e => .error (prior.getD e)
  | .ok rest => .ok (doneRows ++ rest)

theorem firstPass_notMiss :
    firstPass src kind pos hp ≠ .error .miss := by
  have ne (t : Token) (e : Failure) : atToken t e ≠ .miss := by
    cases e <;> simp [atToken]
  rw [firstPass]
  split
  · simp
  split
  · simp
  split
  · simp [ne]
  split
  · simp [ne]
  simp

theorem firstPass_scan_error {err : Diagnostic} (hs : scan src pos .normal kind.mode = .error err) :
    firstPass src kind pos hp = .error (.lexical err) := by
  rw [firstPass, hs]

theorem firstPass_eof {t : Token} (hs : scan src pos .normal kind.mode = .ok t)
    (eof : t.kind = .eof) : firstPass src kind pos hp = .ok [] := by
  rw [firstPass, hs]
  simp [eof]

theorem firstPass_error {t : Token} {reason : Failure} (hs : scan src pos .normal kind.mode = .ok t)
    (more : t.kind ≠ .eof) (failed : firstElement (src := src) kind pos hp = .error reason) :
    firstPass src kind pos hp = .error (atToken t reason) := by
  rw [firstPass, hs]
  simp only [ite_eq_right (show ¬(t.kind == .eof) = true from fun h => more (eq_of_beq h)), failed]

theorem firstAppend_step {t : Token} {entry : {e : FirstElement src kind // e.item.start = pos}}
    (hs : scan src pos .normal kind.mode = .ok t) (more : t.kind ≠ .eof)
    (read : firstElement (src := src) kind pos hp = .ok entry)
    (doneRows : FirstRows src kind) (prior : Option Failure) :
    firstAppend doneRows prior (firstPass src kind pos hp) =
      firstAppend (doneRows ++ [entry.val]) (prior.or (entry.val.diagnostic.map (atToken t)))
        (firstPass src kind entry.val.item.stop entry.val.item.progress.2) := by
  rw [firstPass, hs]
  simp only [ite_eq_right (show ¬(t.kind == .eof) = true from fun h => more (eq_of_beq h)), read]
  cases next : firstPass src kind entry.val.item.stop entry.val.item.progress.2 with
  | ok tail => simp [firstAppend]
  | error why =>
    have ne : why ≠ .miss := by
      intro bad
      subst why
      exact firstPass_notMiss next
    cases prior
    · cases entry.val.diagnostic with
      | some => rfl
      | none => cases why <;> first | contradiction | rfl
    · rfl

end Spec.TypeScript.Full
