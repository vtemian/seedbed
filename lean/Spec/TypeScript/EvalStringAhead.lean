import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

variable {src : Source} {pos stop : Nat} {ctx : Context} {tr : Derivation}
  {Out : Rule → Type} {r : Rule} {call : Call Out} {units : List Nat}

theorem stringAhead_some :
    stringAhead src pos = some units ↔ ∃ items start s,
      scanLeading src pos .normal = .ok (items, start) ∧
      stringLiteral src start = .ok (some s) ∧ s.value = units := by
  unfold stringAhead
  cases scanLeading src pos .normal with
  | error => simp
  | ok pair =>
    obtain ⟨items, start⟩ := pair
    simp [and_assoc]
    cases stringLiteral src start with
    | error => simp
    | ok value => cases value <;> simp

theorem stringAhead_hit :
    eval (owner := r) src call ctx pos .stringAhead = .hit units stop tr ↔
      stringAhead src pos = some units ∧ stop = pos ∧ tr = {} := by
  rw [eval]
  cases stringAhead src pos <;> simp [eq_comm]

example : stringAhead (ascii " /*x*/ 'constr\\u0075ctor'") 0 =
    some (ascii "constructor") := by decide +kernel
example : stringAhead (ascii "\"\\uD800\"") 0 = some [0xd800] := by decide +kernel
example : stringAhead (ascii "'oops") 0 = none := by decide +kernel
example : stringAhead (ascii "constructor") 0 = none := by decide +kernel

end Spec.TypeScript.Initial
