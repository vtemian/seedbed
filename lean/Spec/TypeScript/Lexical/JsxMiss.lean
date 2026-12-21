import Spec.TypeScript.Lexical.JsxText

namespace Spec.TypeScript

private theorem ascii_head {src : Source} {pos value next : Nat}
    (h : sourceCharacter src pos = .scalar value next) (hv : value < 128) :
    src[pos]? = some value := by
  unfold sourceCharacter at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  next v w hw =>
    cases h
    obtain ⟨_, _, _, _, hit, _⟩ := List.findSome?_eq_some_iff.mp hw
    dsimp only at hit
    split at hit
    next hs =>
      cases hit
      have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).2
      rw [Lexical.utf8, ite_eq_left hv] at he
      have ha := List.take_append_drop w (src.drop pos)
      rw [← he] at ha
      rw [← List.head?_drop]
      exact congrArg List.head? ha.symm
    · contradiction
  · contradiction

theorem jsxText_none {src : Source} {pos : Nat} :
    jsxText src pos = .ok none ↔ pos = src.length ∨ (jsxDelimiter src pos).isSome = true := by
  unfold jsxText
  cases hd : jsxDelimiter src pos with
  | some => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, or_false]
    constructor
    · intro h
      split at h
      · contradiction
      next stop state hr =>
        split at h
        next hs =>
          subst stop
          obtain ⟨_, _, he⟩ := jsxTextRun_ok.mp hr
          obtain ⟨hl, hb⟩ := jsxDelimiter_none.mp hd
          rcases jsxTextStep_none.mp he with he | ⟨n, he | ⟨he, _⟩⟩
          · unfold sourceCharacter at he
            split at he <;> grind
          · exact (hb (ascii_head he (by decide))).elim
          · exact (hl (ascii_head he (by decide))).elim
        · cases h
    · rintro rfl
      have he : jsxTextStep src src.length = .ok none := by simp [jsxTextStep, sourceCharacter]
      rw [jsxTextRun, he]
      simp

end Spec.TypeScript
