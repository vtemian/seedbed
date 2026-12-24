import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Initial

variable {src : Source} {pos : Nat} {goals : List Goal} {mode : Mode}

private theorem replay_cons {t : Token} {ts : List Token}
    (h : replay src pos goals mode = some (t :: ts)) :
    scan src pos t.goal mode = .ok t ∧
      (ts ≠ [] → t.kind ≠ .eof ∧ replay src t.span.stop goals.tail mode = some ts) := by
  cases goals with
  | nil => cases h
  | cons goal goals =>
    rw [replay] at h
    split at h
    · contradiction
    next first hs =>
      have hg := (scan_valid hs).2.1
      split at h
      · split at h
        · cases h
          simp [hg, hs]
        · contradiction
      next hn =>
        obtain ⟨_, hr, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact ⟨by rwa [hg], fun _ => ⟨hn, hr⟩⟩

variable {pre rest : List Token} {a b : Token}

theorem replay_adjacent (h : replay src pos goals mode = some (pre ++ a :: b :: rest)) :
    a.kind ≠ .eof ∧ scan src a.span.stop b.goal mode = .ok b := by
  induction pre generalizing pos goals with
  | nil =>
    obtain ⟨hn, hr⟩ := (replay_cons h).2 (by simp)
    exact ⟨hn, (replay_cons hr).1⟩
  | cons t pre ih =>
    exact ih ((replay_cons h).2 (by simp)).2

theorem replay_jsx_child (h : replay src pos goals mode = some (pre ++ a :: b :: rest))
    (hg : b.goal = .jsxChild) : b.span.start = a.span.stop ∧ b.leading = [] := by
  have hs := (replay_adjacent h).2
  rw [hg] at hs
  exact scan_jsx_child hs

example : replay (ascii "<A>{/*x*/} // </A>") 0
    [.jsxTag, .jsxTag, .jsxTag, .jsxChild, .normal, .jsxChild, .jsxChild, .jsxTag, .jsxTag, .normal]
    .tsx = some [
      ⟨.less, ⟨0, 1⟩, [], .jsxTag, .plain⟩,
      ⟨.identifier, ⟨1, 2⟩, [], .jsxTag, .plain⟩,
      ⟨.greater, ⟨2, 3⟩, [], .jsxTag, .plain⟩,
      ⟨.leftBrace, ⟨3, 4⟩, [], .jsxChild, .plain⟩,
      ⟨.rightBrace, ⟨9, 10⟩, [⟨.blockComment false, ⟨4, 9⟩⟩], .normal, .plain⟩,
      ⟨.jsxText, ⟨10, 14⟩, [], .jsxChild, .plain⟩,
      ⟨.lessSlash, ⟨14, 16⟩, [], .jsxChild, .plain⟩,
      ⟨.identifier, ⟨16, 17⟩, [], .jsxTag, .plain⟩,
      ⟨.greater, ⟨17, 18⟩, [], .jsxTag, .plain⟩,
      ⟨.eof, ⟨18, 18⟩, [], .normal, .plain⟩] := by decide +kernel

example : replay (ascii "/*x*/") 0 [.normal, .jsxChild] .tsx = none := by decide +kernel

end Spec.TypeScript.Initial
