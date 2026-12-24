import Spec.TypeScript.Lexical.Comment
import Spec.TypeScript.Lexical.Space

namespace Spec.TypeScript

def sourceStart (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match matchBytes src pos [35, 33] with
  | some body =>
    if pos = 0 then .ok (some ⟨.hashbang, ⟨pos, runEnd beforeLine src body⟩⟩)
    else .error ⟨.misplacedHashbang, pos⟩
  | none =>
    if pos = 0 then
      match matchBytes src pos [239, 187, 191] with
      | some mark => .ok (some ⟨.space, ⟨pos, spaceCursor src mark⟩⟩)
      | none => .ok none
    else .ok none

theorem sourceStart_progress {src : Source} {pos : Nat} {t : Trivia}
    (h : sourceStart src pos = .ok (some t)) :
    pos = 0 ∧ t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold sourceStart at h
  split at h
  next body hb =>
    split at h
    next hp =>
      cases h
      obtain ⟨lo, hi⟩ := matchBytes_progress hb (by decide)
      obtain ⟨mid, last⟩ := runEnd_bounds (keep := beforeLine) hi
      exact ⟨hp, rfl, Nat.lt_of_lt_of_le lo mid, last⟩
    · contradiction
  next =>
    split at h
    next hp =>
      split at h
      next mark hm =>
        cases h
        obtain ⟨lo, hi⟩ := matchBytes_progress hm (by decide)
        rcases spaceCursor_bounds src mark with he | ⟨mid, last⟩
        · exact ⟨hp, rfl, he.symm ▸ lo, he.symm ▸ hi⟩
        · exact ⟨hp, rfl, Nat.lt_trans lo mid, last⟩
      · cases h
    · cases h

theorem sourceStart_at_end (src : Source) : sourceStart src src.length = .ok none := by
  have hr : readByte src src.length = none := by simp [readByte]
  simp [sourceStart, matchBytes, hr]

end Spec.TypeScript
