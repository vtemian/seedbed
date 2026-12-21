import Spec.TypeScript.Eval
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Initial

variable {src : Source} {pos : Nat} {goal : Goal} {kind : TokenKind} {ctx : Context}
  {Out : Rule → Type} {owner : Rule} {call : Call Out}

theorem look_tok_iff (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (owner : Rule) (goal : Goal) (kind : TokenKind) :
    let result := eval (owner := owner) src call ctx pos (.look (.tok goal kind))
    let hit := ∃ t, scan src pos goal ctx.mode = .ok t ∧ t.kind = kind ∧ t.kind ≠ .eof
    (result = .hit () pos {} ↔ hit) ∧ (result = .fail .miss ↔ ¬ hit) := by
  dsimp only
  rw [eval, eval]
  cases scan src pos goal ctx.mode with
  | error => simp [Failure.speculate]
  | ok t =>
    by_cases h : t.kind = kind ∧ t.kind ≠ .eof
    · simp [h.1, h.1 ▸ h.2]
    · simp [Failure.speculate, h]

theorem look_tok_retry {α} (body fallback : Form Out owner α)
    (h : eval (owner := owner) src call ctx pos (.look (.tok goal kind)) = .fail .miss) :
    eval src call ctx pos (.choice (.map Prod.snd (.seq (.look (.tok goal kind)) body)) fallback) =
      eval src call ctx pos fallback := by
  rw [eval, eval, eval, h]

theorem look_tok_error {α} {d : Diagnostic} (body fallback : Form Out owner α) (kind : TokenKind)
    (h : scan src pos goal ctx.mode = .error d) :
    eval src call ctx pos (.choice (.map Prod.snd (.seq (.look (.tok goal kind)) body)) fallback) =
      eval src call ctx pos fallback := by
  apply look_tok_retry
  exact (look_tok_iff src call ctx pos owner goal kind).2.mpr (by simp [h])

variable {mode : Mode} {t : Token}

theorem replay_last (h : scan src pos goal mode = .ok t) :
    replay src pos [goal] mode = if t.kind = .eof then some [t] else none := by
  simp [replay, h]

theorem replay_after_eof (next : Goal) (rest : List Goal)
    (h : scan src pos goal mode = .ok t) (he : t.kind = .eof) :
    replay src pos (goal :: next :: rest) mode = none := by
  rw [replay, h]
  simp [he]

private def probe (s : String) (goal : Goal) (want fallback : TokenKind) : Reply Token :=
  eval (Out := fun _ => Token) (owner := .primary_expression) (ascii s)
    (fun _ _ _ => .fail .miss) (.root .ts) 1
    (.choice (.map Prod.snd (.seq (.look (.tok goal want)) (.tok goal want))) (.tok .normal fallback))

example : scan (ascii "x /[/") 1 .regex .ts = .error ⟨.unterminatedRegex, 2⟩ := by decide +kernel

example : probe "x /[/" .regex .regex .slash =
    let t : Token := ⟨.slash, ⟨2, 3⟩, [⟨.space, ⟨1, 2⟩⟩], .normal, .plain⟩
    .hit t 3 { tokens := [t] } := by decide +kernel

example : probe "x>>" .typeDelimiter .rightShift .rightShift =
    let t : Token := ⟨.rightShift, ⟨1, 3⟩, [], .normal, .plain⟩
    .hit t 3 { tokens := [t] } := by decide +kernel

example : probe "x>>" .typeDelimiter .greater .rightShift =
    let t : Token := ⟨.greater, ⟨1, 2⟩, [], .typeDelimiter, .plain⟩
    .hit t 2 { tokens := [t] } := by decide +kernel

end Spec.TypeScript.Initial
