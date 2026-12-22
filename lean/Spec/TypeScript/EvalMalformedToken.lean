import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

variable {src : Source} {pos stop : Nat} {ctx : Context} {mode : Mode} {tr : Derivation}
  {Out : Rule → Type} {r : Rule} {call : Call Out}

theorem malformedToken_iff (hp : pos ≤ src.length) :
    malformedToken src pos mode = true ↔ ∃ d items start,
      scan src pos .normal mode = .error d ∧
      scanLeading src pos .normal = .ok (items, start) ∧ recognizedTokenError src start d.kind = true := by
  unfold malformedToken scan
  rw [ite_eq_right (Nat.not_lt.mpr hp)]
  cases scanLeading src pos .normal with
  | error => simp
  | ok pair =>
    obtain ⟨items, start⟩ := pair
    simp [and_assoc]
    cases goalLexeme src pos start .normal mode with
    | error => simp
    | ok token =>
      obtain ⟨_, _, _⟩ := token
      simp

theorem malformedToken_hit :
    eval (owner := r) src call ctx pos .malformedToken = .hit () stop tr ↔
      malformedToken src pos ctx.mode = true ∧ stop = pos ∧ tr = {} := by
  rw [eval]
  cases malformedToken src pos ctx.mode <;> simp [eq_comm]

theorem malformedToken_continue {α : Type} (body : Form Out r α) :
    eval src call ctx pos (.map Prod.snd (.seq .malformedToken body)) =
      if malformedToken src pos ctx.mode then eval src call ctx pos body else .fail .miss := by
  rw [eval, eval, eval]
  cases malformedToken src pos ctx.mode
  · rfl
  · cases h : eval src call ctx pos body <;> simp [h, Derivation.append]

theorem malformedToken_replay (hp : pos ≤ src.length) (h : malformedToken src pos ctx.mode = true) :
    ∃ d, scan src pos .normal ctx.mode = .error d ∧
      eval (owner := r) src call ctx pos (.seq .malformedToken (.peek .normal)) =
        .fail (.lexical d) := by
  obtain ⟨d, _, _, hs, _⟩ := (malformedToken_iff hp).mp h
  exact ⟨d, hs, by simp [eval, h, hs]⟩

example : malformedToken (ascii "( /*x*/ #1") 1 .ts = true := by decide +kernel
example : malformedToken (ascii "(#name") 1 .tsx = false := by decide +kernel
example : malformedToken (ascii "(\\u{61") 1 .ts = true := by decide +kernel
example : malformedToken (ascii "('") 1 .tsx = true := by decide +kernel
example : malformedToken (ascii "(`") 1 .ts = true := by decide +kernel
example : malformedToken (ascii "(0x") 1 .ts = true := by decide +kernel
example : malformedToken (ascii "(\\") 1 .ts = false := by decide +kernel
example : malformedToken [0xc2, 0xa3] 0 .tsx = false := by decide +kernel
example : malformedToken (ascii "(/*") 1 .ts = false := by decide +kernel
example : malformedToken (ascii "(#!") 1 .ts = false := by decide +kernel

end Spec.TypeScript.Initial
