import Spec.TypeScript.Token

namespace Spec.TypeScript

abbrev PunctuatorEntry := TokenKind × List Nat

def punctuatorTails : Nat → List PunctuatorEntry
  | 33 => [(.strictNotEqual, [61, 61]), (.notEqual, [61]), (.bang, [])]
  | 37 => [(.percentAssign, [61]), (.percent, [])]
  | 38 => [(.logicalAndAssign, [38, 61]), (.logicalAnd, [38]), (.ampersandAssign, [61]),
      (.ampersand, [])]
  | 40 => [(.leftParen, [])]
  | 41 => [(.rightParen, [])]
  | 42 => [(.powerAssign, [42, 61]), (.power, [42]), (.starAssign, [61]), (.star, [])]
  | 43 => [(.increment, [43]), (.plusAssign, [61]), (.plus, [])]
  | 44 => [(.comma, [])]
  | 45 => [(.decrement, [45]), (.minusAssign, [61]), (.minus, [])]
  | 46 => [(.ellipsis, [46, 46]), (.dot, [])]
  | 47 => [(.slashAssign, [61]), (.slash, [])]
  | 58 => [(.colon, [])]
  | 59 => [(.semicolon, [])]
  | 60 => [(.leftShiftAssign, [60, 61]), (.lessSlash, [47]), (.lessEqual, [61]),
      (.leftShift, [60]), (.less, [])]
  | 61 => [(.strictEqual, [61, 61]), (.equalEqual, [61]), (.arrow, [62]), (.equal, [])]
  | 62 => [(.unsignedRightShiftAssign, [62, 62, 61]), (.unsignedRightShift, [62, 62]),
      (.rightShiftAssign, [62, 61]), (.greaterEqual, [61]), (.rightShift, [62]), (.greater, [])]
  | 63 => [(.nullishAssign, [63, 61]), (.questionDot, [46]), (.nullish, [63]), (.question, [])]
  | 64 => [(.at, [])]
  | 91 => [(.leftBracket, [])]
  | 93 => [(.rightBracket, [])]
  | 94 => [(.caretAssign, [61]), (.caret, [])]
  | 123 => [(.leftBrace, [])]
  | 124 => [(.logicalOrAssign, [124, 61]), (.logicalOr, [124]), (.barAssign, [61]), (.bar, [])]
  | 125 => [(.rightBrace, [])]
  | 126 => [(.tilde, [])]
  | _ => []

def ordinaryPunctuators : List PunctuatorEntry :=
  (List.range 128).flatMap fun b => (punctuatorTails b).map fun (k, bs) => (k, b :: bs)

def punctuatorSpellings : List PunctuatorEntry :=
  ordinaryPunctuators ++ [(.hash, [35]), (.backtick, [96])]

def punctuatorCollisions : List (TokenKind × TokenKind) :=
  punctuatorSpellings.flatMap fun (k, bs) =>
    punctuatorSpellings.filterMap fun (j, cs) =>
      if bs.length < cs.length && bs.isPrefixOf cs then some (k, j) else none

theorem punctuatorTails_ordered (b : Nat) :
    (punctuatorTails b).Pairwise (fun a c => c.2.length ≤ a.2.length) ∧
    (punctuatorTails b).length ≤ 6 := by
  unfold punctuatorTails
  split <;> decide +kernel

theorem punctuatorTails_ascii {b : Nat} (h : punctuatorTails b ≠ []) : b < 128 := by
  unfold punctuatorTails at h
  split at h <;> first | decide | contradiction

theorem ordinaryPunctuators_iff {k : TokenKind} {b : Nat} {bs : List Nat} :
    (k, b :: bs) ∈ ordinaryPunctuators ↔ (k, bs) ∈ punctuatorTails b := by
  constructor
  · intro h
    obtain ⟨_, _, he⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨_, _⟩, hm, eq⟩ := List.mem_map.mp he
    cases eq
    exact hm
  · intro h
    have hl := punctuatorTails_ascii (List.ne_nil_of_mem h)
    exact List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hl, List.mem_map.mpr ⟨(k, bs), h, rfl⟩⟩

theorem punctuatorSpellings_valid :
    punctuatorSpellings.length = 61 ∧ (punctuatorSpellings.map Prod.fst).Nodup ∧
    (punctuatorSpellings.map Prod.snd).Nodup ∧ TokenKind.eof ∉ punctuatorSpellings.map Prod.fst ∧
    punctuatorSpellings.all (fun e => 1 ≤ e.2.length && e.2.length ≤ 4 &&
      e.2.all (fun b => 0 < b && b < 128)) = true := by decide +kernel

theorem punctuatorCollisions_count : punctuatorCollisions.length = 45 := by decide +kernel

end Spec.TypeScript
