import Spec.TypeScript.Rank

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {owner : Rule} {α : Type} {src : Source} {call : Call Out}
  {ctx : Context} {pos stop : Nat} {goal : Goal} {token : Token} {trace : Derivation}

theorem observe_hit_iff {a : Form Out owner α} {x : α} :
    eval src call ctx pos (.observe a) = .hit x stop trace ↔
      (∃ q tr, eval src call ctx pos a = .hit x q tr) ∧ stop = pos ∧ trace = {} := by
  rw [eval]
  cases eval src call ctx pos a <;> simp [eq_comm]

theorem observe_fail_iff {a : Form Out owner α} {reason : Failure} :
    eval src call ctx pos (.observe a) = .fail reason ↔
      eval src call ctx pos a = .fail reason := by
  rw [eval]
  cases eval src call ctx pos a <;> simp

theorem peek_hit_iff :
    eval (owner := owner) src call ctx pos (.peek goal) = .hit token stop trace ↔
      scan src pos goal ctx.mode = .ok token ∧ stop = pos ∧ trace = {} := by
  rw [eval]
  cases scan src pos goal ctx.mode <;> simp [eq_comm]

theorem peek_fail_iff {reason : Failure} :
    eval (owner := owner) src call ctx pos (.peek goal) = .fail reason ↔
      ∃ d, scan src pos goal ctx.mode = .error d ∧ reason = .lexical d := by
  rw [eval]
  cases scan src pos goal ctx.mode <;> simp [eq_comm]

theorem peek_continue (body : Form Out owner α)
    (h : eval (owner := owner) src call ctx pos (.peek goal) = .hit token stop trace) :
    eval src call ctx pos (.map Prod.snd (.seq (.peek goal) body)) = eval src call ctx pos body := by
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp h
  rw [eval, eval, h]
  dsimp only
  cases eval src call ctx stop body <;> rfl

theorem peek_retry (fallback : Form Out owner Token) {d : Diagnostic}
    (h : scan src pos goal ctx.mode = .error d) :
    eval src call ctx pos (.choice (.attempt (.peek goal)) fallback) =
      eval src call ctx pos fallback := by
  rw [eval, eval, eval, h]
  rfl

theorem peek_guard (p : Context → Token → Bool) (h : scan src pos goal ctx.mode = .ok token) :
    eval (owner := owner) src call ctx pos (.guard p (.peek goal)) =
      if p ctx token then .hit token pos {} else .fail .miss := by
  rw [eval, eval, h]

theorem peek_repeat (d : Ranks) (g : Grammar Out) (after : Bool) (goal : Goal) :
    guarded (owner := owner) d g after (.many (.peek goal)) = false := by
  simp [guarded, advances]

theorem peek_guarded (d : Ranks) (g : Grammar Out) (after : Bool) (goal : Goal) (a : Form Out owner α) :
    guarded d g after (.seq (.peek goal) a) = guarded d g after a := by
  simp [guarded, advances]

namespace PeekExamples

private abbrev Probe := Form (fun _ => Token) .statement

private def probe (text : String) (term : Probe α) : Reply α :=
  eval (ascii text) (fun r _ _ => .fail (.pending r)) (.root .ts) 1 term

private def eof : Token := ⟨.eof, ⟨6, 6⟩, [⟨.blockComment true, ⟨1, 6⟩⟩], .normal, .plain⟩

example : probe "x/*\n*/" (.peek .normal) = .hit eof 1 {} := by decide +kernel
example : probe "x/*\n*/" (.tok .normal .eof) = .fail .miss := by decide +kernel
example : probe "x/*\n*/" (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal)) =
    .fail .miss := by decide +kernel
example : probe "x /[/" (.peek .regex) = .fail (.lexical ⟨.unterminatedRegex, 2⟩) := by
  decide +kernel
example : probe "x /[/" (.look (.peek .regex)) = .fail .miss := by decide +kernel
example : probe "x /[/" (.observe (.tok .regex .regex)) =
    .fail (.lexical ⟨.unterminatedRegex, 2⟩) := by decide +kernel
example : probe "x*U" (.observe (.map Prod.snd (.seq (tok .star) (.peek .normal)))) =
    .hit ⟨.identifier, ⟨2, 3⟩, [], .normal, .plain⟩ 1 {} := by decide +kernel
example : probe "x;" (.many (.peek .normal)) = .fail .noProgress := by decide +kernel

example : probe "x>>" (.seq (.peek .normal) (.tok .typeDelimiter .greater)) =
    let shift : Token := ⟨.rightShift, ⟨1, 3⟩, [], .normal, .plain⟩
    let close : Token := ⟨.greater, ⟨1, 2⟩, [], .typeDelimiter, .plain⟩
    .hit (shift, close) 2 { tokens := [close] } := by decide +kernel

end PeekExamples

end Spec.TypeScript.Initial
