import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.DriverRun

namespace Spec.TypeScript.Full

open Initial

def spreadFinish (ctx : Context) (pos : Nat) (dots : Token) (child : Reply Node) : Reply Node :=
  match cutReply dots.span.stop child with
  | .fail why => .fail why
  | .hit value stop tr =>
    .hit (Node.inContext ctx ⟨dots.span.start, value.span.stop⟩ .spreadElement (.child value .nil))
      stop ⟨dots :: tr.tokens, ⟨.spread_element, "dots", pos, stop⟩ :: tr.marks⟩

def spreadElementReply (src : Source) (ctx : Context) (pos : Nat)
    (assignment : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .ellipsis then spreadFinish ctx pos t (assignment t.span.stop)
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos d stop : Nat}
  {dots : Token} {child : Reply Node} {node : Node} {tr : Derivation} {extra : Rule → Bool}

theorem spreadFinish_committed : spreadFinish ctx pos dots child ≠ .fail .miss := by
  cases child with
  | hit => simp [spreadFinish, cutReply]
  | fail why => cases why <;> simp [spreadFinish, cutReply]

theorem eval_spreadElement :
    eval src call ctx pos spreadElement =
      spreadElementReply src ctx pos (call .assignment_expression (ctx.enter .freshAssignment)) := by
  rw [spreadElement, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval,
    spreadElementReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .ellipsis
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, eval_cut, eval_within,
        eval_ref, spreadFinish]
      cases cutReply t.span.stop (call .assignment_expression (ctx.enter .freshAssignment)
          t.span.stop) <;> rfl
    · simp [hk, markReply]

theorem run_incremental_spread_element (d : Nat) (on : extra .spread_element = true) :
    run (incremental extra) src (d + 1) .spread_element ctx pos =
      spreadElementReply src ctx pos
        (run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment)) := by
  rw [run, incremental_step (body := spreadElement) on rfl]
  exact eval_spreadElement (call := run (incremental extra) src d)

theorem incremental_hit_full {r : Rule} {v : Value r}
    (hit : run (incremental extra) src d r ctx pos = .hit v stop tr) :
    run grammar src d r ctx pos = .hit v stop tr := by
  have done : ∀ s, run (incremental extra) src d r ctx pos ≠ .fail (.pending s) := by
    intro s
    rw [hit]
    intro eq
    cases eq
  rw [← incremental_full done, hit]

theorem incremental_spread_kind
    (hit : run (incremental extra) src d .spread_element ctx pos = .hit node stop tr) :
    node.kind = .spreadElement := by
  have result := incremental_hit_full hit
  cases d with
  | zero => cases result
  | succ d =>
    change eval src (run grammar src d) ctx pos spreadElement = _ at result
    obtain ⟨_, _, inner, _⟩ := eval_tag_hit.mp result
    obtain ⟨⟨_, _⟩, _, rfl⟩ := eval_mapWithContext_hit.mp inner
    rfl

theorem incremental_spread_not_omitted
    (hit : run (incremental extra) src d .spread_element ctx pos = .hit node stop tr) :
    node.kind ≠ .omittedExpression := by
  rw [incremental_spread_kind hit]
  decide

private theorem yieldChoice_hit {a b : Body .yield_expression Node}
    (hit : eval src call ctx pos (.choice a b) = .hit node stop tr) :
    eval src call ctx pos a = .hit node stop tr ∨ eval src call ctx pos b = .hit node stop tr := by
  rw [eval] at hit
  split at hit
  · exact .inr hit
  · exact .inl hit

theorem incremental_yield_kind
    (hit : run (incremental extra) src d .yield_expression ctx pos = .hit node stop tr) :
    node.kind = .yieldExpression := by
  have result := incremental_hit_full hit
  cases d with
  | zero => cases result
  | succ d =>
    change eval src (run grammar src d) ctx pos yieldExpression = _ at result
    rw [yieldExpression] at result
    rcases yieldChoice_hit result with delegate | rest
    · obtain ⟨_, _, inner, _⟩ := eval_tag_hit.mp delegate
      obtain ⟨⟨⟨_, _⟩, _, _⟩, _, rfl⟩ := eval_mapWithContext_hit.mp inner
      rfl
    rcases yieldChoice_hit rest with value | bare
    · obtain ⟨_, _, inner, _⟩ := eval_tag_hit.mp value
      obtain ⟨⟨⟨_, _⟩, _, _⟩, _, rfl⟩ := eval_mapWithContext_hit.mp inner
      rfl
    · obtain ⟨_, _, inner, _⟩ := eval_tag_hit.mp bare
      obtain ⟨_, _, rfl⟩ := eval_mapWithContext_hit.mp inner
      rfl

theorem incremental_assignment_not_omitted (on : extra .assignment_expression = true)
    (off : extra .arrow_function = false)
    (hit : run (incremental extra) src d .assignment_expression ctx pos = .hit node stop tr) :
    node.kind ≠ .omittedExpression := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run, runFrom_incremental_assignment d on off, afterYieldReply] at hit
    cases hy : runFrom (incremental extra) src d none .yield_expression ctx pos with
    | fail why =>
      rw [hy] at hit
      cases why <;> cases d <;> simp [choiceReply, markReply] at hit
    | hit v q first =>
      rw [hy] at hit
      cases hit
      rw [incremental_yield_kind (extra := extra) (d := d) (ctx := ctx) hy]
      decide

end Spec.TypeScript.Full
