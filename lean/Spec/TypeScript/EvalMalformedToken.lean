import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

variable {src : Source} {pos stop : Nat} {ctx : Context} {mode : Mode} {tr : Derivation}
  {k : MalformedKind} {Out : Rule → Type} {r : Rule} {call : Call Out}

theorem malformedKind_privateName_iff {start : Nat} {kind : DiagnosticKind} :
    malformedKind src start kind = some .privateName ↔
      recognizedTokenError src start kind = true ∧ src[start]? = some 35 := by
  cases hs : src[start]? with
  | none => simp [malformedKind, readByte, hs]
  | some byte =>
    simp [malformedKind, readByte, hs]
    split <;> grind

theorem malformedToken_iff (hp : pos ≤ src.length) :
    malformedToken src pos mode = some k ↔ ∃ d items start,
      scan src pos .normal mode = .error d ∧
      scanLeading src pos .normal = .ok (items, start) ∧ malformedKind src start d.kind = some k := by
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
    eval (owner := r) src call ctx pos .malformedToken = .hit k stop tr ↔
      malformedToken src pos ctx.mode = some k ∧ stop = pos ∧ tr = {} := by
  rw [eval]
  cases malformedToken src pos ctx.mode <;> simp [eq_comm]

theorem malformedToken_seq {α : Type} (body : Form Out r α)
    (h : malformedToken src pos ctx.mode = some k) :
    eval src call ctx pos (.seq .malformedToken body) =
      eval src call ctx pos (.map (fun x => (k, x)) body) := by
  rw [eval, eval, h, eval]
  cases hb : eval src call ctx pos body <;> simp [hb, Derivation.append]

theorem malformedToken_continue {α : Type} (body : Form Out r α) :
    eval src call ctx pos (.map Prod.snd (.seq .malformedToken body)) =
      if (malformedToken src pos ctx.mode).isSome then eval src call ctx pos body else .fail .miss := by
  rw [eval, eval, eval]
  cases malformedToken src pos ctx.mode
  · rfl
  · cases h : eval src call ctx pos body <;> simp [h, Derivation.append]

theorem malformedToken_replay (hp : pos ≤ src.length) (h : malformedToken src pos ctx.mode = some k) :
    ∃ d, scan src pos .normal ctx.mode = .error d ∧
      eval (owner := r) src call ctx pos (.seq .malformedToken (.peek .normal)) =
        .fail (.lexical d) := by
  obtain ⟨d, _, _, hs, _⟩ := (malformedToken_iff hp).mp h
  exact ⟨d, hs, by simp [eval, h, hs]⟩

example : malformedToken (ascii "( /*x*/ #1") 1 .ts = some .privateName := by decide +kernel
example : malformedToken (ascii "(#\\u{61") 1 .tsx = some .privateName := by decide +kernel
example : malformedToken (ascii "(#name") 1 .tsx = none := by decide +kernel
example : malformedToken (ascii "(\\u{61") 1 .ts = some .name := by decide +kernel
example : malformedToken (ascii "('") 1 .tsx = some .string := by decide +kernel
example : malformedToken (ascii "(`") 1 .ts = some .template := by decide +kernel
example : malformedToken (ascii "(0x") 1 .ts = some .number := by decide +kernel
example : malformedToken (ascii "(\\") 1 .ts = none := by decide +kernel
example : malformedToken [0xc2, 0xa3] 0 .tsx = none := by decide +kernel
example : malformedToken (ascii "(/*") 1 .ts = none := by decide +kernel
example : malformedToken (ascii "(#!") 1 .ts = none := by decide +kernel

end Spec.TypeScript.Initial
