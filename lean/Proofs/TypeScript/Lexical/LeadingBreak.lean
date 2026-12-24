import Proofs.TypeScript.Lexical.CommentBreak
import Proofs.TypeScript.Lexical.StartBreak
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript

theorem BreakFlag.append {src : Source} {pos mid stop : Nat} {a b : Bool}
    (left : BreakFlag src pos mid a) (right : BreakFlag src mid stop b)
    (lo : pos ≤ mid) (hi : mid ≤ stop) : BreakFlag src pos stop (a || b) := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with ha | hb
    · obtain ⟨i, n, hp, hn, hl⟩ := left.1 ha
      exact ⟨i, n, hp, Nat.le_trans hn hi, hl⟩
    · obtain ⟨i, n, hp, hn, hl⟩ := right.1 hb
      exact ⟨i, n, Nat.le_trans lo hp, hn, hl⟩
  · intro h i hp hn
    obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp h
    rcases Nat.lt_or_ge i mid with hm | hm
    · exact left.2 ha i hp hm
    · exact right.2 hb i hm hn

theorem BreakFlag.iff {src : Source} {pos stop : Nat} {flag : Bool}
    (h : BreakFlag src pos stop flag) :
    flag = true ↔ ∃ i n, pos ≤ i ∧ n ≤ stop ∧ lineTerminatorSequence src i = some n := by
  refine ⟨h.1, ?_⟩
  rintro ⟨i, n, hp, hn, hl⟩
  cases hf : flag with
  | true => rfl
  | false =>
    rw [h.2 hf i hp (Nat.lt_of_lt_of_le (lineTerminatorSequence_progress hl).1 hn)] at hl
    contradiction

namespace Initial

theorem ordinaryTrivia_break {src : Source} {pos : Nat} {t : Trivia}
    (h : ordinaryTrivia src pos = .ok (some t)) : BreakFlag src pos t.span.stop t.hasLineBreak := by
  unfold ordinaryTrivia at h
  split at h
  · contradiction
  split at h
  next stop hs =>
    cases h
    exact ⟨fun _ => ⟨pos, stop, le_rfl, le_rfl, hs⟩, by simp [Trivia.hasLineBreak]⟩
  next =>
    dsimp only at h
    split at h
    · cases h
      rw [spaceCursor_eq]
      exact ⟨by simp [Trivia.hasLineBreak], fun _ _ lo hi =>
        (spaceRun_complete src pos).1.no_line lo hi⟩
    · exact comment_line h

theorem triviaStep_break {src : Source} {pos : Nat} {t : Trivia}
    (h : triviaStep src pos = .ok (some t)) : BreakFlag src pos t.span.stop t.hasLineBreak := by
  unfold triviaStep at h
  split at h
  · exact ordinaryTrivia_break h
  next item hs =>
    cases h
    exact sourceStart_break hs
  · contradiction

theorem leading_break {src : Source} {pos stop : Nat} {items : List Trivia}
    (h : leading src pos = .ok (items, stop)) :
    BreakFlag src pos stop (items.any Trivia.hasLineBreak) := by
  rw [leading] at h
  split at h
  · contradiction
  · cases h
    exact ⟨by simp, fun _ _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩
  next t ht =>
    obtain ⟨_, hl, hh⟩ := triviaStep_progress ht
    split at h
    · contradiction
    next tail last he =>
      cases h
      exact (triviaStep_break ht).append (leading_break he) hl.le (leading_valid hh he).1.bounds.1
termination_by src.length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

theorem scan_break {src : Source} {pos : Nat} {goal : Goal} {mode : Mode} {t : Token}
    (h : scan src pos goal mode = .ok t) :
    BreakFlag src pos t.span.start t.precedingLineBreak := by
  unfold scan at h
  split at h
  · contradiction
  next =>
    split at h
    · contradiction
    next items start he =>
      split at h
      · contradiction
      · cases h
        unfold scanLeading at he
        split at he
        · cases he
          exact ⟨by simp [Token.precedingLineBreak], fun _ _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩
        · exact leading_break he

end Initial
end Spec.TypeScript
