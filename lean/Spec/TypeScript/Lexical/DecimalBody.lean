import Spec.TypeScript.Lexical.Decimal
import Spec.TypeScript.Lexical.LegacyInteger

namespace Spec.TypeScript

structure DecimalBody where
  stop : Nat
  separated : Bool
  fraction : Bool
  exponent : Option ExponentSign
  deriving DecidableEq, Repr

def withExponent (src : Source) (part : DigitRun) (dot : Bool) : Except Diagnostic DecimalBody :=
  match exponent src part.stop with
  | .error d => .error d
  | .ok none => .ok ⟨part.stop, part.separated, dot, none⟩
  | .ok (some e) => .ok ⟨e.stop, part.separated || e.separated, dot, some e.sign⟩

def decimalTail (src : Source) (whole : DigitRun) : Except Diagnostic DecimalBody :=
  match fraction src whole.stop with
  | .error d => .error d
  | .ok none => withExponent src whole false
  | .ok (some f) => withExponent src ⟨f.stop, whole.separated || f.separated⟩ true

def dotFraction (src : Source) (pos : Nat) : Except Diagnostic (Option DecimalBody) :=
  match matchBytes src pos [46] with
  | none => .ok none
  | some start =>
    if src[start]?.any Radix.decimal.accepts then
      match requiredDigits src start .decimal with
      | .error d => .error d
      | .ok r => (withExponent src r true).map some
    else .ok none

def legacyError (src : Source) (pos : Nat) (legacy : LegacyInteger) : Diagnostic :=
  if legacy.octal then ⟨.legacyOctal, pos⟩
  else
    match decimalTail src ⟨legacy.stop, false⟩ with
    | .error d => d
    | .ok _ => ⟨.leadingZero, pos⟩

def decimalBody (src : Source) (pos : Nat) : Except Diagnostic (Option DecimalBody) :=
  match legacyInteger src pos with
  | some legacy => .error (legacyError src pos legacy)
  | none =>
    match decimalInteger src pos with
    | .error d => .error d
    | .ok none => dotFraction src pos
    | .ok (some whole) => (decimalTail src whole).map some

variable {src : Source} {pos : Nat} {part : DigitRun} {body : DecimalBody}

theorem decimalBody_legacy {b : Nat} {bs : Source} (hs : src.drop pos = 48 :: b :: bs)
    (hd : Radix.decimal.accepts b = true) :
    let bytes := (src.drop pos).takeWhile Radix.decimal.accepts
    decimalBody src pos = .error
      (if bytes.all Radix.octal.accepts then ⟨.legacyOctal, pos⟩
       else match decimalTail src ⟨pos + bytes.length, false⟩ with
         | .error d => d
         | .ok _ => ⟨.leadingZero, pos⟩) := by
  have hz : Radix.decimal.accepts 48 = true := rfl
  have ho : Radix.octal.accepts 48 = true := rfl
  simp [decimalBody, legacyInteger, hs, hd, legacyTail_eq, legacyError, hz, ho,
    Nat.add_assoc, Nat.add_comm 2]

theorem withExponent_bounds {dot : Bool} (hb : part.stop ≤ src.length)
    (h : withExponent src part dot = .ok body) :
    part.stop ≤ body.stop ∧ body.stop ≤ src.length := by
  unfold withExponent at h
  split at h
  · contradiction
  · cases h; exact ⟨Nat.le_refl _, hb⟩
  next e he =>
    cases h
    obtain ⟨hl, hh⟩ := exponent_progress he
    exact ⟨Nat.le_of_lt hl, hh⟩

theorem decimalTail_bounds (hb : part.stop ≤ src.length)
    (h : decimalTail src part = .ok body) :
    part.stop ≤ body.stop ∧ body.stop ≤ src.length := by
  unfold decimalTail at h
  split at h
  · contradiction
  · exact withExponent_bounds hb h
  next f hf =>
    obtain ⟨hl, hh⟩ := fraction_progress hf
    obtain ⟨hlo, hhi⟩ := withExponent_bounds
      (part := ⟨f.stop, part.separated || f.separated⟩) hh h
    exact ⟨Nat.le_trans (Nat.le_of_lt hl) hlo, hhi⟩

theorem decimalBody_map_some {r : Except Diagnostic DecimalBody}
    (h : r.map some = .ok (some body)) : r = .ok body := by
  cases r <;> simp [Except.map] at h ⊢
  exact h

theorem dotFraction_progress (h : dotFraction src pos = .ok (some body)) :
    pos < body.stop ∧ body.stop ≤ src.length := by
  unfold dotFraction at h
  split at h
  · cases h
  next start hd =>
    obtain ⟨he, _⟩ := matchBytes_bounds hd
    have hp : pos < start := by rw [he]; exact Nat.lt_succ_self _
    split at h
    · split at h
      · contradiction
      next r hr =>
        obtain ⟨hl, hh⟩ := requiredDigits_progress hr
        obtain ⟨hlo, hhi⟩ := withExponent_bounds hh (decimalBody_map_some h)
        exact ⟨Nat.lt_of_lt_of_le (Nat.lt_trans hp hl) hlo, hhi⟩
    · cases h

theorem decimalBody_progress (h : decimalBody src pos = .ok (some body)) :
    pos < body.stop ∧ body.stop ≤ src.length := by
  unfold decimalBody at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact dotFraction_progress h
    next r hr =>
      obtain ⟨hl, hh⟩ := decimalInteger_progress hr
      obtain ⟨hlo, hhi⟩ := decimalTail_bounds hh (decimalBody_map_some h)
      exact ⟨Nat.lt_of_lt_of_le hl hlo, hhi⟩

end Spec.TypeScript
