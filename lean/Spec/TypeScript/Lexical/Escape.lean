import Spec.TypeScript.Lexical.Line

namespace Spec.TypeScript

def hexDigit (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 65 ≤ b ∧ b ≤ 70 then some (b - 55)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 87)
  else none

theorem hexDigit_lt {b d : Nat} (h : hexDigit b = some d) : d < 16 := by
  unfold hexDigit at h
  split at h
  next hb =>
    cases h
    exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hb.2 48) (by decide)
  split at h
  next hb =>
    cases h
    exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hb.2 55) (by decide)
  split at h
  next hb =>
    cases h
    exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hb.2 87) (by decide)
  contradiction

structure HexRun where
  value : Nat
  next : Nat
  deriving DecidableEq, Repr

def hexDigits (src : Source) (pos value : Nat) : Nat → Option HexRun
  | 0 => some ⟨value, pos⟩
  | limit + 1 =>
    match readByte src pos with
    | none => some ⟨value, pos⟩
    | some step =>
      match hexDigit step.value with
      | none => some ⟨value, pos⟩
      | some digit =>
        let n := value * 16 + digit
        if n ≤ 0x10FFFF then hexDigits src step.next n limit else none

inductive EscapeForm where
  | fixed | braced
  deriving DecidableEq, Repr

structure UnicodeEscape where
  value : Nat
  next : Nat
  form : EscapeForm
  deriving DecidableEq, Repr

def escapeHead (src : Source) (pos : Nat) : Option (EscapeForm × HexRun) := do
  let start ← matchBytes src pos [92, 117]
  match matchBytes src start [123] with
  | none =>
    let digits ← hexDigits src start 0 4
    if digits.next - start = 4 then some (.fixed, digits) else none
  | some first =>
    let digits ← hexDigits src first 0 src.length
    if first < digits.next then some (.braced, digits) else none

def finishEscape (src : Source) (head : EscapeForm × HexRun) : Option UnicodeEscape :=
  match head with
  | (.fixed, digits) => some ⟨digits.value, digits.next, .fixed⟩
  | (.braced, digits) => do
    let stop ← matchBytes src digits.next [125]
    return ⟨digits.value, stop, .braced⟩

def unicodeEscape (src : Source) (pos : Nat) : Option UnicodeEscape :=
  (escapeHead src pos).bind (finishEscape src)

theorem hexDigits_bounds {src : Source} {pos value limit : Nat} {r : HexRun}
    (hp : pos ≤ src.length) (hv : value ≤ 0x10FFFF) (h : hexDigits src pos value limit = some r) :
    pos ≤ r.next ∧ r.next ≤ src.length ∧ r.value ≤ 0x10FFFF := by
  induction limit generalizing pos value with
  | zero =>
    rw [hexDigits] at h
    cases h
    exact ⟨Nat.le_refl _, hp, hv⟩
  | succ limit ih =>
    rw [hexDigits] at h
    split at h
    · cases h
      exact ⟨Nat.le_refl _, hp, hv⟩
    next step hs =>
      split at h
      · cases h
        exact ⟨Nat.le_refl _, hp, hv⟩
      next digit _ =>
        dsimp only at h
        split at h
        next hn =>
          obtain ⟨lo, hi⟩ := readByte_progress hs
          obtain ⟨hl, hr⟩ := ih hi hn h
          exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le lo hl), hr⟩
        · contradiction

theorem escapeHead_bounds {src : Source} {pos : Nat} {head : EscapeForm × HexRun}
    (h : escapeHead src pos = some head) :
    pos < head.2.next ∧ head.2.next ≤ src.length ∧ head.2.value ≤ 0x10FFFF := by
  unfold escapeHead at h
  obtain ⟨start, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he, hb⟩ := matchBytes_bounds hs
  have hlo : pos < start := by rw [he]; exact Nat.lt_add_of_pos_right (by decide)
  split at h
  · obtain ⟨digits, hd, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      obtain ⟨hl, hr⟩ := hexDigits_bounds (hb (by decide)) (Nat.zero_le _) hd
      exact ⟨Nat.lt_of_lt_of_le hlo hl, hr⟩
    · contradiction
  next first hf =>
    obtain ⟨digits, hd, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      obtain ⟨he', hb'⟩ := matchBytes_bounds hf
      have hmid : start < first := by rw [he']; exact Nat.lt_add_of_pos_right (by decide)
      obtain ⟨hl, hr⟩ := hexDigits_bounds (hb' (by decide)) (Nat.zero_le _) hd
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_trans hlo hmid) hl, hr⟩
    · contradiction

theorem unicodeEscape_bounds {src : Source} {pos : Nat} {e : UnicodeEscape}
    (h : unicodeEscape src pos = some e) :
    pos < e.next ∧ e.next ≤ src.length ∧ e.value ≤ 0x10FFFF := by
  obtain ⟨⟨form, digits⟩, hh, hf⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lo, hi, hv⟩ := escapeHead_bounds hh
  cases form with
  | fixed =>
    rw [finishEscape] at hf
    cases hf
    exact ⟨lo, hi, hv⟩
  | braced =>
    obtain ⟨stop, hs, he⟩ := Option.bind_eq_some_iff.mp hf
    cases he
    obtain ⟨hw, hb⟩ := matchBytes_bounds hs
    exact ⟨Nat.lt_of_lt_of_le lo (hw.symm ▸ Nat.le_add_right _ _), hb (by decide), hv⟩

end Spec.TypeScript
