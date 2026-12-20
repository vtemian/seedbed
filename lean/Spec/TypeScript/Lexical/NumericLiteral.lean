import Spec.TypeScript.Lexical.DecimalBody
import Spec.TypeScript.Lexical.NumericBoundary
import Spec.TypeScript.Lexical.PrefixedInteger

namespace Spec.TypeScript

structure NumericLiteral where
  stop : Nat
  radix : Radix
  separated : Bool
  fraction : Bool
  exponent : Option ExponentSign
  bigint : Bool
  deriving DecidableEq, Repr

def bigintSuffix (src : Source) (pos : Nat) : Nat × Bool :=
  match matchBytes src pos [110] with
  | none => (pos, false)
  | some stop => (stop, true)

def prefixedNumber (src : Source) (radix : Radix) (run : DigitRun) : NumericLiteral :=
  let suffix := bigintSuffix src run.stop
  ⟨suffix.1, radix, run.separated, false, none, suffix.2⟩

def decimalNumber (src : Source) (body : DecimalBody) : NumericLiteral :=
  let suffix := if body.fraction || body.exponent.isSome then (body.stop, false)
    else bigintSuffix src body.stop
  ⟨suffix.1, .decimal, body.separated, body.fraction, body.exponent, suffix.2⟩

abbrev NumericResult := Except Diagnostic (Option NumericLiteral)

def numericLiteral (src : Source) (pos : Nat) : NumericResult :=
  match integerPrefix src pos with
  | some (radix, start) =>
    match requiredDigits src start radix with
    | .error d => .error d
    | .ok run => .ok (some (prefixedNumber src radix run))
  | none =>
    match decimalBody src pos with
    | .error d => .error d
    | .ok none => .ok none
    | .ok (some body) =>
      let n := decimalNumber src body
      match numericBoundary src pos n.stop (!body.fraction && body.exponent.isSome) with
      | some d => .error d
      | none => .ok (some n)

def bigint (src : Source) (pos : Nat) : NumericResult :=
  match numericLiteral src pos with
  | .ok (some n) => if n.bigint then .ok (some n) else .ok none
  | other => other

variable {src : Source} {pos start : Nat} {n : NumericLiteral}

theorem bigint_iff : bigint src pos = .ok (some n) ↔
    numericLiteral src pos = .ok (some n) ∧ n.bigint = true := by
  unfold bigint
  cases numericLiteral src pos with
  | error => simp
  | ok r =>
    cases r with
    | none => simp
    | some v => cases hf : v.bigint <;> simp [hf] <;> grind

theorem numericLiteral_iff : numericLiteral src pos = .ok (some n) ↔
    (∃ radix run, prefixedInteger src pos radix = .ok (some run) ∧
      n = prefixedNumber src radix run) ∨
    (integerPrefix src pos = none ∧ ∃ body, decimalBody src pos = .ok (some body) ∧
      n = decimalNumber src body ∧
      numericBoundary src pos n.stop (!body.fraction && body.exponent.isSome) = none) := by
  simp only [prefixedInteger_iff, ← requiredDigits_iff]
  cases hp : integerPrefix src pos with
  | some pair =>
    obtain ⟨radix, offset⟩ := pair
    have hs := (integerPrefix_iff.mp hp).2.2.1
    subst offset
    cases hr : requiredDigits src (pos + 2) radix <;> simp [numericLiteral, hp, hr, and_assoc, eq_comm]
  | none =>
    cases hd : decimalBody src pos with
    | error => simp [numericLiteral, hp, hd]
    | ok r =>
      cases r with
      | none => simp [numericLiteral, hp, hd]
      | some body =>
        simp only [numericLiteral, hp, hd]
        split <;> simp_all <;> grind

private theorem bigintSuffix_bounds (h : start ≤ src.length) :
    start ≤ (bigintSuffix src start).1 ∧ (bigintSuffix src start).1 ≤ src.length := by
  unfold bigintSuffix
  split
  · exact ⟨Nat.le_refl _, h⟩
  next stop hs =>
    obtain ⟨he, hb⟩ := matchBytes_bounds hs
    exact ⟨by rw [he]; exact Nat.le_succ _, hb (by decide)⟩

private theorem bigintSuffix_some (h : (bigintSuffix src start).2 = true) :
    matchBytes src start [110] = some (bigintSuffix src start).1 := by
  unfold bigintSuffix at h ⊢
  split <;> simp_all

theorem bigint_form (h : bigint src pos = .ok (some n)) :
    n.fraction = false ∧ n.exponent = none ∧
      ∃ stem, pos < stem ∧ matchBytes src stem [110] = some n.stop := by
  obtain ⟨hl, hb⟩ := bigint_iff.mp h
  rcases numericLiteral_iff.mp hl with ⟨radix, run, hr, rfl⟩ | ⟨_, body, hd, rfl, _⟩
  · exact ⟨rfl, rfl, run.stop, (prefixedInteger_progress hr).1, bigintSuffix_some hb⟩
  · have hp := (decimalBody_progress hd).1
    unfold decimalNumber at hb ⊢
    dsimp only at hb ⊢
    split at hb
    · contradiction
    next he =>
      have ht : body.fraction = false ∧ body.exponent = none := by simpa using he
      exact ⟨ht.1, ht.2, body.stop, hp, by rw [ite_eq_right he]; exact bigintSuffix_some hb⟩

theorem decimal_boundary (h : numericLiteral src pos = .ok (some n)) (hd : n.radix = .decimal) :
    src[n.stop]? = none ∨ src[n.stop]? = some 92 ∨ identifierName src n.stop = .ok none := by
  rcases numericLiteral_iff.mp h with ⟨radix, run, hr, rfl⟩ | ⟨_, _, _, _, hn⟩
  · have hm := (integerPrefix_iff.mp (prefixedInteger_iff.mp hr).1).2.1
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hm
    change radix = .decimal at hd
    rw [hd] at he
    unfold radixMarker at he
    split at he <;> contradiction
  · exact numericBoundary_none_iff.mp hn

theorem numericLiteral_progress (h : numericLiteral src pos = .ok (some n)) :
    pos < n.stop ∧ n.stop ≤ src.length := by
  rcases numericLiteral_iff.mp h with ⟨radix, run, hr, rfl⟩ | ⟨_, body, hb, rfl, _⟩
  · obtain ⟨hl, hh⟩ := prefixedInteger_progress hr
    obtain ⟨hv, hw⟩ := bigintSuffix_bounds hh
    exact ⟨Nat.lt_of_lt_of_le hl hv, hw⟩
  · obtain ⟨hl, hh⟩ := decimalBody_progress hb
    unfold decimalNumber
    dsimp only
    split
    · exact ⟨hl, hh⟩
    · obtain ⟨hv, hw⟩ := bigintSuffix_bounds hh
      exact ⟨Nat.lt_of_lt_of_le hl hv, hw⟩

end Spec.TypeScript
