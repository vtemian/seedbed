import Spec.TypeScript.Lexical.Comment
import Spec.TypeScript.Lexical.Space

namespace Spec.TypeScript

namespace Initial

def triviaStep (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match lineTerminatorSequence src pos with
  | some stop => .ok (some ⟨.lineTerminator, ⟨pos, stop⟩⟩)
  | none =>
    let stop := spaceCursor src pos
    if pos < stop then .ok (some ⟨.space, ⟨pos, stop⟩⟩)
    else comment src pos

theorem triviaStep_progress {src : Source} {pos : Nat} {t : Trivia}
    (h : triviaStep src pos = .ok (some t)) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold triviaStep at h
  split at h
  next stop hs =>
    cases h
    exact ⟨rfl, lineTerminatorSequence_progress hs⟩
  next =>
    dsimp only at h
    split at h
    next hp =>
      cases h
      exact ⟨rfl, (spaceCursor_bounds src pos).resolve_left (Nat.ne_of_gt hp)⟩
    · exact comment_progress h

example : triviaStep [120, 9, 11, 12, 32, 13] 1 =
    .ok (some ⟨.space, ⟨1, 5⟩⟩) := by with_unfolding_all rfl

example : triviaStep ([120, 0x85, 32, 0x200B, 0xFEFF, 0x2028].flatMap Lexical.utf8) 1 =
    .ok (some ⟨.space, ⟨1, 10⟩⟩) := by with_unfolding_all rfl

example : triviaStep [13, 10, 32] 0 =
    .ok (some ⟨.lineTerminator, ⟨0, 2⟩⟩) := by rfl

example : triviaStep [47, 47, 0, 226, 128, 169] 0 =
    .ok (some ⟨.lineComment, ⟨0, 3⟩⟩) := by with_unfolding_all rfl

example : triviaStep [47, 42, 42, 47, 10] 0 =
    .ok (some ⟨.blockComment false, ⟨0, 4⟩⟩) := by with_unfolding_all rfl

example : triviaStep [47, 42, 226, 128, 168, 42, 47, 42, 47] 0 =
    .ok (some ⟨.blockComment true, ⟨0, 7⟩⟩) := by with_unfolding_all rfl

example : triviaStep [47, 42, 47] 0 = .error ⟨.unterminatedComment, 3⟩ := by
  with_unfolding_all rfl
example : triviaStep [47, 120, 47] 0 = .ok none := by with_unfolding_all rfl
example : triviaStep [] 0 = .ok none := by with_unfolding_all rfl

end Initial
end Spec.TypeScript
