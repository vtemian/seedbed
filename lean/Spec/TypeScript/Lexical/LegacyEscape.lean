import Spec.TypeScript.Lexical.Digits

namespace Spec.TypeScript

inductive LegacyEscapeKind where
  | octal | nonOctalDecimal
  deriving DecidableEq, Repr

structure LegacyEscape where
  kind : LegacyEscapeKind
  next : Nat
  deriving DecidableEq, Repr

def octalStep (src : Source) (pos : Nat) : Nat :=
  match readByte src pos with
  | none => pos
  | some step => if Radix.octal.accepts step.value then step.next else pos

def legacyEscape (src : Source) (pos : Nat) : Option LegacyEscape := do
  let start ← matchBytes src pos [92]
  let first ← readByte src start
  if first.value = 48 ∧ src[first.next]?.any Radix.decimal.accepts = false then none
  else if Radix.octal.accepts first.value then
    let second := octalStep src first.next
    let stop := if first.value ≤ 51 ∧ first.next < second then octalStep src second else second
    some ⟨.octal, stop⟩
  else if Radix.decimal.accepts first.value then some ⟨.nonOctalDecimal, first.next⟩
  else none

variable {src : Source} {pos : Nat} {e : LegacyEscape}

theorem octalStep_bounds (h : pos ≤ src.length) :
    pos ≤ octalStep src pos ∧ octalStep src pos ≤ pos + 1 ∧ octalStep src pos ≤ src.length := by
  unfold octalStep
  split
  · simp [h]
  next step hs =>
    have hb := (readByte_progress hs).2
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hs
    split <;> simp [h, hb]

theorem legacyEscape_bounds (h : legacyEscape src pos = some e) :
    pos + 2 ≤ e.next ∧ e.next ≤ pos + 4 ∧ e.next ≤ src.length := by
  unfold legacyEscape at h
  obtain ⟨start, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.mp h
  have hb := (readByte_progress hf).2
  have hn : first.next = pos + 2 := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [(matchBytes_bounds hs).1]
    rfl
  split at h
  · contradiction
  split at h
  · have hs2 := octalStep_bounds hb
    have hs3 := octalStep_bounds hs2.2.2
    dsimp only at h
    split at h <;> cases h <;> dsimp only <;> grind
  · split at h
    · cases h; dsimp only; grind
    · contradiction

theorem legacyEscape_progress (h : legacyEscape src pos = some e) :
    pos < e.next ∧ e.next ≤ src.length := by
  obtain ⟨hl, _, hh⟩ := legacyEscape_bounds h
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hl, hh⟩

private def ascii (text : String) : Source := text.toList.map Char.toNat

example : legacyEscape (ascii "123") 0 = none := by decide
example : legacyEscape (ascii "\\") 0 = none := by decide
example : legacyEscape (ascii "\\x41") 0 = none := by decide
example : legacyEscape (ascii "\\0") 0 = none := by decide
example : legacyEscape (ascii "\\0a") 0 = none := by decide
example : legacyEscape (ascii "\\08") 0 = some ⟨.octal, 2⟩ := by decide
example : legacyEscape (ascii "\\001") 0 = some ⟨.octal, 4⟩ := by decide
example : legacyEscape (ascii "x\\3777") 1 = some ⟨.octal, 5⟩ := by decide
example : legacyEscape (ascii "\\401") 0 = some ⟨.octal, 3⟩ := by decide
example : legacyEscape (ascii "\\7") 0 = some ⟨.octal, 2⟩ := by decide
example : legacyEscape (ascii "\\80") 0 = some ⟨.nonOctalDecimal, 2⟩ := by decide
example : legacyEscape (ascii "x\\9") 1 = some ⟨.nonOctalDecimal, 3⟩ := by decide

end Spec.TypeScript
