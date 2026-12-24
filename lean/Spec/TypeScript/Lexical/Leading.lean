import Spec.TypeScript.Lexical.Trivia

namespace Spec.TypeScript.Initial

def leading (src : Source) (pos : Nat) : Except Diagnostic (List Trivia × Nat) :=
  match _h : triviaStep src pos with
  | .error d => .error d
  | .ok none => .ok ([], pos)
  | .ok (some t) =>
    match leading src t.span.stop with
    | .error d => .error d
    | .ok (items, stop) => .ok (t :: items, stop)
termination_by src.length - pos
decreasing_by
  obtain ⟨_, hl, hh⟩ := triviaStep_progress _h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

theorem leading_valid {src : Source} {pos stop : Nat} {items : List Trivia}
    (hp : pos ≤ src.length) (h : leading src pos = .ok (items, stop)) :
    Covers src.length pos stop (items.map Trivia.span) ∧
    (∀ a ∈ items, a.span.start < a.span.stop) ∧
    stop ≤ src.length ∧ triviaStep src stop = .ok none := by
  rw [leading] at h
  split at h
  · contradiction
  · rename_i he
    cases h
    exact ⟨⟨rfl, hp⟩, by simp, hp, he⟩
  · rename_i t he
    obtain ⟨hs, hl, hh⟩ := triviaStep_progress he
    split at h
    · contradiction
    · rename_i tail last ht
      cases h
      obtain ⟨hc, hw, hb, hn⟩ := leading_valid hh ht
      refine ⟨⟨hs, Nat.le_of_lt hl, hc⟩, List.forall_mem_cons.mpr ⟨?_, hw⟩, hb, hn⟩
      exact hs.symm ▸ hl
termination_by src.length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

example : leading [] 0 = .ok ([], 0) := by with_unfolding_all rfl
example : leading [47, 120, 47] 0 = .ok ([], 0) := by with_unfolding_all rfl

example : leading [97, 32, 9, 47, 47, 98, 13, 10, 120] 1 =
    .ok ([⟨.space, ⟨1, 3⟩⟩, ⟨.lineComment, ⟨3, 6⟩⟩, ⟨.lineTerminator, ⟨6, 8⟩⟩], 8) := by
  with_unfolding_all rfl

example : leading [47, 42, 226, 128, 169, 42, 47, 32] 0 =
    .ok ([⟨.blockComment true, ⟨0, 7⟩⟩, ⟨.space, ⟨7, 8⟩⟩], 8) := by
  with_unfolding_all rfl

example : leading [32, 47, 42] 0 = .error ⟨.unterminatedComment, 3⟩ := by
  with_unfolding_all rfl

end Spec.TypeScript.Initial
