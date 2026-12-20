import Spec.TypeScript.Lexical.Digits

namespace Spec.TypeScript

structure LegacyInteger where
  stop : Nat
  octal : Bool
  deriving DecidableEq, Repr

def legacyTail (pos : Nat) (octal : Bool) : Source → LegacyInteger
  | [] => ⟨pos, octal⟩
  | b :: bs =>
    if Radix.decimal.accepts b then
      legacyTail (pos + 1) (octal && Radix.octal.accepts b) bs
    else ⟨pos, octal⟩

def legacyInteger (src : Source) (pos : Nat) : Option LegacyInteger :=
  match src.drop pos with
  | 48 :: b :: bs =>
    if Radix.decimal.accepts b then some (legacyTail (pos + 2) (Radix.octal.accepts b) bs)
    else none
  | _ => none

theorem legacyTail_eq (bs : Source) (pos : Nat) (octal : Bool) :
    legacyTail pos octal bs =
      ⟨pos + (bs.takeWhile Radix.decimal.accepts).length,
        octal && (bs.takeWhile Radix.decimal.accepts).all Radix.octal.accepts⟩ := by
  induction bs generalizing pos octal with
  | nil => simp [legacyTail]
  | cons b bs ih =>
    by_cases h : Radix.decimal.accepts b
    · simp [legacyTail, h, ih, Nat.add_assoc, Nat.add_comm 1, Bool.and_assoc]
    · simp [legacyTail, h]

variable {src : Source} {pos : Nat} {run : LegacyInteger}

theorem legacyInteger_ok (h : legacyInteger src pos = some run) :
    ∃ b bs, (src.drop pos).takeWhile Radix.decimal.accepts = 48 :: b :: bs ∧
      run.stop = pos + 2 + bs.length ∧
      (run.octal = true ↔ ∀ d ∈ 48 :: b :: bs, Radix.octal.accepts d = true) := by
  unfold legacyInteger at h
  split at h
  next b bs he =>
    split at h
    next hd =>
      rw [legacyTail_eq] at h
      cases h
      refine ⟨b, bs.takeWhile Radix.decimal.accepts, ?_, rfl, ?_⟩
      · have hz : Radix.decimal.accepts 48 = true := rfl
        simp [he, hz, hd]
      · have hz : Radix.octal.accepts 48 = true := rfl
        simp [hz, List.all_eq_true]
    · contradiction
  · contradiction

theorem legacyInteger_progress (h : legacyInteger src pos = some run) :
    pos < run.stop ∧ run.stop ≤ src.length := by
  obtain ⟨b, bs, he, hp, _⟩ := legacyInteger_ok h
  have hl := (List.takeWhile_prefix (l := src.drop pos) Radix.decimal.accepts).length_le
  rw [he, List.length_drop, List.length_cons, List.length_cons] at hl
  grind

theorem legacyInteger_longest {bs : Source} (h : legacyInteger src pos = some run)
    (hd : ∀ b ∈ bs, Radix.decimal.accepts b = true) (hp : bs <+: src.drop pos) :
    pos + bs.length ≤ run.stop := by
  obtain ⟨b, tail, he, hs, _⟩ := legacyInteger_ok h
  obtain ⟨rest, hr⟩ := hp
  rw [← hr, List.takeWhile_append_of_pos hd] at he
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons] at hl
  grind

end Spec.TypeScript
