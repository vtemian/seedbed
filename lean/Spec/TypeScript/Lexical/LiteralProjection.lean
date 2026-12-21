import Spec.TypeScript.Lexical.NumericLiteral
import Spec.TypeScript.Lexical.StringFlags
import Spec.TypeScript.Lexical.StringLiteralValid

namespace Spec.TypeScript

private def replayNumeric (isBigInt : Bool) (src : Source) (span : Span) : Option NumericLiteral :=
  match numericLiteral src span.start with
  | .ok (some n) => if n.stop = span.stop ∧ n.bigint = isBigInt then some n else none
  | _ => none

private theorem replayNumeric_iff {isBigInt : Bool} {src : Source} {span : Span} {n : NumericLiteral} :
    replayNumeric isBigInt src span = some n ↔
      numericLiteral src span.start = .ok (some n) ∧ n.stop = span.stop ∧ n.bigint = isBigInt := by
  unfold replayNumeric
  cases numericLiteral src span.start with
  | error => simp
  | ok r =>
    cases r with
    | none => simp
    | some m => split <;> simp_all <;> grind

def replayNumber := replayNumeric false

def replayBigInt := replayNumeric true

theorem replayNumber_iff {src : Source} {span : Span} {n : NumericLiteral} :
    replayNumber src span = some n ↔
      numericLiteral src span.start = .ok (some n) ∧ n.stop = span.stop ∧ n.bigint = false :=
  replayNumeric_iff

theorem replayBigInt_iff {src : Source} {span : Span} {n : NumericLiteral} :
    replayBigInt src span = some n ↔ bigint src span.start = .ok (some n) ∧ n.stop = span.stop := by
  rw [replayBigInt, replayNumeric_iff, bigint_iff]
  exact ⟨fun ⟨h, e, b⟩ => ⟨⟨h, b⟩, e⟩, fun ⟨⟨h, b⟩, e⟩ => ⟨h, e, b⟩⟩

def replayStringLiteral (src : Source) (span : Span) : Option StringLiteral :=
  match stringLiteral src span.start with
  | .ok (some s) => if s.span = span then some s else none
  | _ => none

theorem replayStringLiteral_iff {src : Source} {span : Span} {s : StringLiteral} :
    replayStringLiteral src span = some s ↔
      stringLiteral src span.start = .ok (some s) ∧ s.span = span := by
  unfold replayStringLiteral
  cases stringLiteral src span.start with
  | error => simp
  | ok r =>
    cases r with
    | none => simp
    | some t => split <;> simp_all <;> grind

theorem replayStringLiteral_of_scan {src : Source} {pos : Nat} {s : StringLiteral}
    (h : stringLiteral src pos = .ok (some s)) :
    replayStringLiteral src s.span = some s := by
  rw [replayStringLiteral_iff, (stringLiteral_valid h).1]
  exact ⟨h, rfl⟩

def numericFlags (n : NumericLiteral) : Nat :=
  let base := match n.radix with
    | .decimal => 0
    | .hex => 64
    | .binary => 128
    | .octal => 256
  base + (if n.exponent.isSome then 16 else 0) + (if n.separated then 512 else 0)

private def ascii (text : String) : Source := text.toList.map Char.toNat

example : (replayBigInt (ascii " 0b1_0n;") ⟨1, 7⟩).map NumericLiteral.separated = some true := by decide +kernel
example : replayBigInt (ascii "42") ⟨0, 2⟩ = none := by decide +kernel
example : replayBigInt (ascii "42n") ⟨0, 2⟩ = none := by decide +kernel
example : (replayNumber (ascii " 1_2.3e-4;") ⟨1, 9⟩).map numericFlags = some 528 := by decide +kernel
example : (replayNumber (ascii "0xAB_CD") ⟨0, 7⟩).map numericFlags = some 576 := by decide +kernel
example : replayNumber (ascii "42n") ⟨0, 3⟩ = none := by decide +kernel
example : replayNumber (ascii "1.e2") ⟨0, 1⟩ = none := by decide +kernel

example : (replayStringLiteral (ascii " '\\uD800';") ⟨1, 9⟩).map StringLiteral.value =
    some [0xD800] := by decide +kernel
example : (replayStringLiteral (ascii "\"\\u{1F350}\"") ⟨0, 11⟩).map (fun s => (s.value, s.flags.braced)) =
    some ([0xD83C, 0xDF50], true) := by decide +kernel
example : replayStringLiteral (ascii "'x';") ⟨0, 2⟩ = none := by decide +kernel
example : replayStringLiteral (ascii "'x';") ⟨0, 4⟩ = none := by decide +kernel
example : replayStringLiteral (ascii "'\\9'") ⟨0, 4⟩ = none := by decide +kernel

end Spec.TypeScript
