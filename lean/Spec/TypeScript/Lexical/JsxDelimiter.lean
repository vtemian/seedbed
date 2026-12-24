import Spec.TypeScript.Lexical.Comment

namespace Spec.TypeScript

def jsxDelimiter (src : Source) (pos : Nat) : Option (TokenKind × Nat) :=
  match matchBytes src pos [60, 47] with
  | some stop => some (.lessSlash, stop)
  | none =>
    match matchBytes src pos [60] with
    | some stop => some (.less, stop)
    | none => (matchBytes src pos [123]).map fun stop => (.leftBrace, stop)

variable {src : Source} {pos stop : Nat} {kind : TokenKind}

theorem jsxDelimiter_none : jsxDelimiter src pos = none ↔
    src[pos]? ≠ some 60 ∧ src[pos]? ≠ some 123 := by
  cases h : src[pos]? <;> simp [jsxDelimiter, matchBytes, readByte, h]
  grind

theorem jsxDelimiter_some : jsxDelimiter src pos = some (kind, stop) ↔
    (kind = .lessSlash ∧ matchBytes src pos [60, 47] = some stop) ∨
    (kind = .less ∧ matchBytes src pos [60] = some stop ∧ src[stop]? ≠ some 47) ∨
    (kind = .leftBrace ∧ matchBytes src pos [123] = some stop) := by
  cases h : src[pos]? <;> cases h' : src[pos + 1]? <;>
    simp [jsxDelimiter, matchBytes, readByte, h, h'] <;> grind

theorem jsxDelimiter_valid (h : jsxDelimiter src pos = some (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  rcases jsxDelimiter_some.mp h with ⟨rfl, hm⟩ | ⟨rfl, hm, _⟩ | ⟨rfl, hm⟩ <;>
    exact ⟨by decide, matchBytes_progress hm (by decide)⟩

theorem jsxDelimiter_longest (h : jsxDelimiter src pos = some (kind, stop))
    {bs : Source} {other : Nat} (hd : bs ∈ [[60, 47], [60], [123]])
    (hm : matchBytes src pos bs = some other) : other ≤ stop := by
  have hp := (jsxDelimiter_valid h).2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [jsxDelimiter, hm] at h
    cases h
    exact Nat.le_refl _
  · rw [(matchBytes_bounds hm).1]
    exact hp
  · rw [(matchBytes_bounds hm).1]
    exact hp

example : jsxDelimiter [60, 47, 42] 0 = some (.lessSlash, 2) := by decide +kernel
example : jsxDelimiter [60, 60, 47] 0 = some (.less, 1) := by decide +kernel
example : jsxDelimiter [60, 60, 47] 1 = some (.lessSlash, 3) := by decide +kernel
example : jsxDelimiter [60] 0 = some (.less, 1) := by decide +kernel
example : jsxDelimiter [32, 123, 125] 0 = none := by decide +kernel
example : jsxDelimiter [32, 123, 125] 1 = some (.leftBrace, 2) := by decide +kernel
example : jsxDelimiter [32, 123, 125] 2 = none := by decide +kernel
example : jsxDelimiter [62] 0 = none := by decide +kernel
example : jsxDelimiter [60] 1 = none := by decide +kernel

end Spec.TypeScript
