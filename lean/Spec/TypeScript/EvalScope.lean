import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {owner : Rule} {α β : Type}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {scope : Scope}

theorem eval_within (a : Form Out owner α) :
    eval src call ctx pos (.within scope a) = eval src call (ctx.enter scope) pos a := by
  rw [eval]

theorem within_continue {v : α} {tr : Derivation} (a : Form Out owner α) (b : Form Out owner β)
    (h : eval src call (ctx.enter scope) pos a = .hit v stop tr) :
    eval src call ctx pos (.seq (.within scope a) b) =
      match eval src call ctx stop b with
      | .fail reason => .fail reason
      | .hit w last rest => .hit (v, w) last (tr.append rest) := by
  rw [eval, eval_within, h]
  dsimp only
  cases eval src call ctx stop b <;> rfl

theorem within_retry {reason : Failure} (a b : Form Out owner α)
    (h : eval src call (ctx.enter scope) pos a = .fail reason)
    (hs : reason.speculate = .miss) :
    eval src call ctx pos (.choice (.attempt (.within scope a)) b) = eval src call ctx pos b := by
  rw [eval, eval, eval_within, h]
  simp only [hs]

theorem within_look (a : Form Out owner α) :
    eval src call ctx pos (.look (.within scope a)) =
      eval src call (ctx.enter scope) pos (.look a) := by
  rw [eval, eval_within, eval]

namespace ScopeExamples

private abbrev Probe := Form (fun _ => Token) .expression

private def probe (s : String) (term : Probe Token) : Reply Token :=
  eval (ascii s) (fun r _ _ => .fail (.pending r)) (.root .tsx) 0 term

private def inToken : Probe Token :=
  .guard (fun c _ => c.flags.allowIn) (.tok .normal .kwIn)

private def accepted : Reply Token :=
  let t : Token := ⟨.kwIn, ⟨0, 2⟩, [], .normal, .plain⟩
  .hit t 2 { tokens := [t] }

example : probe "in" (.within .disallowIn inToken) = .fail .miss := by decide +kernel
example : probe "in" (.within .disallowIn (.within .allowIn inToken)) = accepted := by decide +kernel
example : probe "in" (.choice (.within .disallowIn inToken) inToken) = accepted := by decide +kernel
example : probe "in" (.choice (.attempt (.within .disallowIn (.cut inToken))) inToken) = accepted := by
  decide +kernel
example : probe "in" (.choice (.attempt (.within .type (.ref .type))) inToken) =
    .fail (.pending .type) := by decide +kernel
example : probe "in" (.map Prod.snd (.seq (.within .disallowIn (.look (.tok .normal .kwIn))) inToken)) =
    accepted := by decide +kernel

example (call : Call Out) (r : Rule) (scope : Scope) (ctx : Context) :
    eval (owner := .expression) [] call ctx 0 (.within scope (.ref r)) =
      call r (ctx.enter scope) 0 := by rfl

end ScopeExamples

end Spec.TypeScript.Initial
