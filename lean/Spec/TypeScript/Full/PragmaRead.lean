import Spec.TypeScript.Full.PragmaOrder

namespace Spec.TypeScript.Full

def readDirective (src : Source) (item : Trivia) : Option Directive :=
  (pragma src item).bind directive

def directives (src : Source) (pos : Nat) :=
  (pragmaPrefix src pos).filterMap (readDirective src)

theorem directives_step (src : Source) (pos : Nat) :
    directives src pos =
      match Initial.triviaStep src pos with
      | .ok (some t) => (readDirective src t).toList ++ directives src t.span.stop
      | .ok none | .error _ => [] := by
  rw [directives, pragmaPrefix]
  cases h : Initial.triviaStep src pos with
  | error => rfl
  | ok r =>
    cases r with
    | none => rfl
    | some t => cases hit : readDirective src t <;> simp [hit, directives]

theorem directives_length (src : Source) (pos : Nat) :
    (directives src pos).length ≤ src.length - pos := by
  rw [directives_step]
  cases he : Initial.triviaStep src pos with
  | error => exact Nat.zero_le _
  | ok r =>
    cases r with
    | none => exact Nat.zero_le _
    | some t =>
      obtain ⟨_, hl, hh⟩ := Initial.triviaStep_progress he
      have step := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl
      have rest := directives_length src t.span.stop
      cases hit : readDirective src t with
      | none => simpa [hit] using Nat.le_of_lt (Nat.lt_of_le_of_lt rest step)
      | some => simpa [hit] using Nat.succ_le_of_lt (Nat.lt_of_le_of_lt rest step)
termination_by src.length - pos
decreasing_by exact step

theorem directives_eq (src : Source) :
    orderedIssues (directives src 0) = pragmaIssues (filePragmas src) := by
  rw [← orderedIssues_eq, directives, filePragmas, List.filterMap_filterMap]
  rfl

end Spec.TypeScript.Full
