import Spec.TypeScript.Eval
import Spec.TypeScript.Lexical.Lexeme

namespace Spec.TypeScript.Initial

variable {src : Source} {pos stop : Nat} {ctx : Context} {tr : Derivation}
  {Out : Rule → Type} {r : Rule} {call : Call Out}

theorem numberAhead_iff :
    numberAhead src pos = true ↔ ∃ items start,
      scanLeading src pos .normal = .ok (items, start) ∧ numericLiteral src start ≠ .ok none := by
  unfold numberAhead
  cases scanLeading src pos .normal with
  | error => simp
  | ok pair =>
    obtain ⟨items, start⟩ := pair
    simp [and_assoc]
    cases hb : readByte src start with
    | some first => exact (numberLead_iff hb).symm
    | none =>
      have he : src[start]? = none := by simpa [readByte] using hb
      simp [numericLiteral_none_iff, he]

theorem numberAhead_hit :
    eval (owner := r) src call ctx pos .numberAhead = .hit () stop tr ↔
      numberAhead src pos = true ∧ stop = pos ∧ tr = {} := by
  rw [eval]
  cases numberAhead src pos <;> simp [eq_comm]

theorem numberAhead_continue {α : Type} (body : Form Out r α)
    (h : numberAhead src pos = true) :
    eval src call ctx pos (.map Prod.snd (.seq .numberAhead body)) =
      eval src call ctx pos body := by
  rw [eval, eval, eval, ite_eq_left h]
  dsimp only
  cases eval src call ctx pos body <;> rfl

theorem numberAhead_scan {items : List Trivia} {start : Nat} (mode : Mode)
    (hp : pos ≤ src.length) (hl : scanLeading src pos .normal = .ok (items, start))
    (h : numberAhead src pos = true) :
    scan src pos .normal mode =
      match numberLexeme src start with
      | .error d => .error d
      | .ok (kind, last) => .ok ⟨kind, ⟨start, last⟩, items, .normal, .plain⟩ := by
  simp only [numberAhead, hl, Option.any_eq_true] at h
  obtain ⟨first, hb, hn⟩ := h
  have hd : nameLead first.value = false ∧ stringLead first.value = false ∧
      templateLead first.value .normal = false := by
    grind [numberLead, digit, nameLead, nameStart, stringLead, templateLead]
  simp [scan, Nat.not_lt.mpr hp, hl, goalLexeme, lexeme, hb, hd.1, hd.2.1, hd.2.2, hn]
  cases numberLexeme src start <;> rfl

example : numberAhead (ascii "- /*x*/ .5") 1 = true := by decide +kernel
example : numberAhead (ascii "-2n") 1 = true := by decide +kernel
example : numberAhead (ascii "-0x >") 1 = true := by decide +kernel
example : scan (ascii "-0x >") 1 .normal .ts = .error ⟨.hexDigitExpected, 3⟩ := by decide +kernel
example : numberAhead (ascii "-.x") 1 = false := by decide +kernel
example : numberAhead (ascii "-#") 1 = false := by decide +kernel
example : numberAhead (ascii "- /*") 1 = false := by decide +kernel
example : numberAhead (ascii "- ") 1 = false := by decide +kernel

end Spec.TypeScript.Initial
