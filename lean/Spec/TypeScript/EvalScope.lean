import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {owner : Rule} {α β : Type}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {scope : Scope}

theorem eval_mapWithContext (build : Context → α → β) (a : Form Out owner α) :
    eval src call ctx pos (.mapWithContext build a) =
      match eval src call ctx pos a with
      | .fail reason => .fail reason
      | .hit value next trace => .hit (build ctx value) next trace := by
  simp only [Form.mapWithContext, eval]
  cases eval src call ctx pos a <;> rfl

theorem eval_within (a : Form Out owner α) :
    eval src call ctx pos (.within scope a) = eval src call (ctx.enter scope) pos a := by
  rw [eval]

theorem within_context :
    eval (owner := owner) src call ctx pos (.seq (.within scope .context) .context) =
      .hit (ctx.enter scope, ctx) pos {} := by rfl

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

private def probe (s : String) (term : Probe α) : Reply α :=
  eval (ascii s) (fun r _ _ => .fail (.pending r)) (.root .tsx) 0 term

private def ambientRetry : Probe Bool :=
  let ordinary : Probe Context := .guard (fun _ c => !c.flags.ambient) .context
  .choice (.map (fun _ => true) (.attempt (.within .ambient (.cut ordinary))))
    (.map (fun c : Context => c.flags.ambient) .context)

example : probe "" ambientRetry = .hit false 0 {} := by decide +kernel

private def signatureFlags (c : Context) := (c.flags.awaitContext, c.flags.yieldContext)

example : probe "" (.within (.functionBody .asyncGenerator)
    (.map (Prod.map signatureFlags signatureFlags) (.seq (.within .type .context) .context))) =
    .hit ((false, false), (true, true)) 0 {} := by decide +kernel

example : probe "in" (.within .ambient
    (.mapWithContext (fun c t => (c.flags.ambient, t.span)) (.tok .normal .kwIn))) =
    .hit (true, ⟨0, 2⟩) 2 { tokens := [⟨.kwIn, ⟨0, 2⟩, [], .normal, .plain⟩] } := by
  decide +kernel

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
