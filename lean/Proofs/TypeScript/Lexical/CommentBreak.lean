import Proofs.TypeScript.Lexical.SpaceBreak
import Proofs.TypeScript.Lexical.RunBreak

namespace Spec.TypeScript

private abbrev beforeBreak : Continue := fun b bs => beforeClose b bs && beforeLine b bs

theorem blockComment_line {src : Source} {pos body : Nat} {t : Trivia}
    (ho : matchBytes src pos [47, 42] = some body) (h : blockComment src pos body = .ok (some t)) :
    BreakFlag src pos t.span.stop t.hasLineBreak := by
  unfold blockComment at h
  dsimp only at h
  split at h
  · contradiction
  next stop he =>
    cases h
    let first := runEnd beforeBreak src body
    let close := runEnd beforeClose src first
    change matchBytes src close [42, 47] = some stop at he
    obtain ⟨hb, hb'⟩ := matchBytes_progress ho (by decide)
    have hf := (runEnd_bounds (keep := beforeBreak) hb').1
    simp only [BreakFlag, Trivia.hasLineBreak, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro hlt
      change first < close at hlt
      cases hn : lineTerminatorSequence src first with
      | some n =>
        refine ⟨first, n, Nat.le_trans (Nat.le_of_lt hb) hf, ?_, hn⟩
        have hstop : stop = close + 2 := (matchBytes_bounds he).1
        rw [hstop]
        exact Nat.le_trans (lineTerminatorSequence_width hn) (Nat.add_le_add_right hlt 2)
      | none =>
        unfold close at hlt
        cases hr : readByte src first with
        | none => simp [runEnd_eof hr] at hlt
        | some s =>
          have hs := runEnd_stopped (keep := beforeBreak) (pos := body) hr
          have hl : beforeLine s.value (src.drop s.next) = true := by
            simp [beforeLine, ← byte_suffix hr, line_drop_none, hn]
          simp [beforeBreak, hl] at hs
          simp [runEnd_step hr, hs] at hlt
    · intro hle i hlo hhi
      rcases Nat.lt_or_ge i body with hi | hi
      · exact delimiter_no_line (.inl rfl) (.inr rfl) ho hlo hi
      rcases Nat.lt_or_ge i first with hi' | hi'
      · exact runEnd_no_line (keep := beforeBreak)
          (fun _ _ hk => (Bool.and_eq_true_iff.mp hk).2) hi hi'
      exact delimiter_no_line (.inr rfl) (.inl rfl) he (Nat.le_trans (Nat.le_of_not_gt hle) hi') hhi

theorem singleLineComment_line {src : Source} {pos : Nat} {t : Trivia}
    (h : singleLineComment src pos = some t) : BreakFlag src pos t.span.stop t.hasLineBreak := by
  unfold singleLineComment at h
  split at h
  next body ho =>
    cases h
    refine ⟨by simp [Trivia.hasLineBreak], ?_⟩
    intro _ i hlo hhi
    rcases Nat.lt_or_ge i body with hi | hi
    · exact delimiter_no_line (.inl rfl) (.inl rfl) ho hlo hi
    exact runEnd_no_line (keep := beforeLine) (fun _ _ hk => hk) hi hhi
  · cases h

theorem multiLineComment_line {src : Source} {pos : Nat} {t : Trivia}
    (h : multiLineComment src pos = .ok (some t)) :
    BreakFlag src pos t.span.stop t.hasLineBreak := by
  unfold multiLineComment at h
  split at h
  next body ho => exact blockComment_line ho h
  · cases h

theorem comment_line {src : Source} {pos : Nat} {t : Trivia}
    (h : comment src pos = .ok (some t)) : BreakFlag src pos t.span.stop t.hasLineBreak := by
  unfold comment at h
  split at h
  next item hs =>
    cases h
    exact singleLineComment_line hs
  · exact multiLineComment_line h

end Spec.TypeScript
