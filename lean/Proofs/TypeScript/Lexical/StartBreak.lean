import Proofs.TypeScript.Lexical.RunBreak
import Proofs.TypeScript.Lexical.SpaceBreak
import Spec.TypeScript.Lexical.Start

namespace Spec.TypeScript

theorem sourceStart_break {src : Source} {pos : Nat} {t : Trivia}
    (h : sourceStart src pos = .ok (some t)) : BreakFlag src pos t.span.stop t.hasLineBreak := by
  unfold sourceStart at h
  split at h
  next body hb =>
    split at h
    · cases h
      refine ⟨by simp [Trivia.hasLineBreak], ?_⟩
      intro _ i lo hi
      rcases Nat.lt_or_ge i body with lt | ge
      · exact hashbang_no_line hb lo lt
      · exact runEnd_no_line (keep := beforeLine) (fun _ _ hk => hk) ge hi
    · cases h
  next =>
    split at h
    · split at h
      next mark hm =>
        cases h
        rw [spaceCursor_eq]
        refine ⟨by simp [Trivia.hasLineBreak], ?_⟩
        intro _ i lo hi
        rcases Nat.lt_or_ge i mark with lt | ge
        · exact bom_no_line hm lo lt
        · exact (spaceRun_complete src mark).1.no_line ge hi
      · cases h
    · cases h

theorem sourceStart_space {src : Source} {pos stop : Nat}
    (h : sourceStart src pos = .ok (some ⟨.space, ⟨pos, stop⟩⟩)) :
    pos = 0 ∧ stop = spaceRun src pos := by
  unfold sourceStart at h
  split at h
  · split at h <;> cases h
  next =>
    split at h
    next hp =>
      split at h
      next mark hm =>
        cases h
        have hpref : Lexical.utf8 0xFEFF <+: src.drop pos := by
          change [239, 187, 191] <+: src.drop pos
          rw [← List.isPrefixOf_iff_prefix, ← matchBytes_suffix, hm]
          rfl
        have hw : whiteSpace src pos = some mark :=
          matchScalar_some_iff.mpr ⟨0xFEFF, sourceCharacter_scalar.mpr
            ⟨by decide, hpref, (matchBytes_bounds hm).1⟩, by decide⟩
        refine ⟨hp, ?_⟩
        rw [spaceRun_step src pos, hw, spaceCursor_eq]
      · cases h
    · cases h

end Spec.TypeScript
