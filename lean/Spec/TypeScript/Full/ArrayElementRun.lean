import Spec.TypeScript.Full.SpreadRun

namespace Spec.TypeScript.Full

open Initial

def spreadChoice (r : Rule) (pos : Nat) (spread assignment : Reply Node) : Reply Node :=
  choiceReply (markReply r "spread" pos spread) (markReply r "assignment" pos assignment)

def arrayElementReply (src : Source) (ctx : Context) (pos : Nat) (spread assignment : Reply Node) :
    Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .comma then
      .hit (Node.inContext ctx ⟨pos, pos⟩ .omittedExpression .nil) t.span.stop
        ⟨[t], [⟨.array_element, "elision", pos, t.span.stop⟩]⟩
    else spreadChoice .array_element pos spread assignment

variable {src : Source} {call : Call Value} {ctx : Context} {pos d stop : Nat} {extra : Rule → Bool}
  {tr : Derivation} {node : Node} {items : Items Node}

theorem eval_arrayElement :
    eval src call ctx pos arrayElement =
      arrayElementReply src ctx pos (call .spread_element ctx pos)
        (call .assignment_expression (ctx.enter .freshAssignment) pos) := by
  rw [arrayElement, eval_choice, elision, eval_tag, ite_eq_left (by rfl),
    eval_mapWithContext, eval, eval_here, arrayElementReply]
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref,
    eval_tag, ite_eq_left (by rfl), eval_within, eval_ref]
  simp only [tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hc : t.kind = .comma <;> simp [hc, choiceReply, markReply, Derivation.append, spreadChoice]

theorem run_incremental_array_element (d : Nat) (on : extra .array_element = true) :
    run (incremental extra) src (d + 1) .array_element ctx pos =
      arrayElementReply src ctx pos (run (incremental extra) src d .spread_element ctx pos)
        (run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment) pos) := by
  rw [run, incremental_step (body := arrayElement) on rfl]
  exact eval_arrayElement (call := run (incremental extra) src d)

theorem run_incremental_argument (d : Nat) (on : extra .argument = true) :
    run (incremental extra) src (d + 1) .argument ctx pos =
      spreadChoice .argument pos
        (run (incremental extra) src d .spread_element ((ctx.enter .allowIn).enter .expression) pos)
        (run (incremental extra) src d .assignment_expression ((ctx.enter .allowIn).enter .expression) pos) := by
  rw [run, incremental_step (body := argument) on rfl]
  change eval src (run (incremental extra) src d) ctx pos argument = _
  simp only [argument, eval_within, eval_choice, eval_tag, eval_ref]
  rfl

theorem spreadChoice_not_omitted {r : Rule} {other : Context}
    (on : extra .assignment_expression = true) (off : extra .arrow_function = false)
    (hit : spreadChoice r pos (run (incremental extra) src d .spread_element ctx pos)
      (run (incremental extra) src d .assignment_expression other pos) = .hit node stop tr) :
    node.kind ≠ .omittedExpression := by
  unfold spreadChoice at hit
  cases hs : run (incremental extra) src d .spread_element ctx pos with
  | hit v q first =>
    rw [hs] at hit
    cases hit
    exact incremental_spread_not_omitted hs
  | fail why =>
    cases why <;> simp [hs, choiceReply, markReply] at hit
    cases ha : run (incremental extra) src d .assignment_expression other pos with
    | fail => simp [ha] at hit
    | hit v q first =>
      rw [ha] at hit
      cases hit
      exact incremental_assignment_not_omitted on off ha

theorem arrayElement_omitted_iff (enabled : extra .array_element = true)
    (on : extra .assignment_expression = true) (off : extra .arrow_function = false)
    (hit : run (incremental extra) src (d + 1) .array_element ctx pos = .hit node stop tr) :
    node.kind = .omittedExpression ↔
      ∃ t : Token, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .comma ∧
        node.span = ⟨pos, pos⟩ ∧ stop = t.span.stop ∧
        tr = ⟨[t], [⟨.array_element, "elision", pos, t.span.stop⟩]⟩ := by
  rw [run_incremental_array_element d enabled, arrayElementReply] at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hc =>
      cases hit
      exact ⟨fun _ => ⟨t, hs, hc, rfl, rfl, rfl⟩, fun _ => rfl⟩
    next hc =>
      simp [spreadChoice_not_omitted on off hit, hs, hc]

theorem arrayElementsProgress :
    ArrayProgress src (run (incremental extra) src d .array_element ctx) := by
  intro p v q first valid hit
  exact incremental_progress (r := .array_element) rfl valid hit

theorem run_incremental_array_elements (d : Nat) (on : extra .array_elements = true) :
    run (incremental extra) src (d + 1) .array_elements ctx pos =
      markReply .array_elements "list" pos
        (arrayItemsRest src ctx.mode (emptyArrayItems pos)
          (run (incremental extra) src d .array_element ctx) (src.length - pos + 1)) := by
  rw [run, incremental_step (body := arrayElements) on rfl]
  change eval src (run (incremental extra) src d) ctx pos arrayElements = _
  rw [arrayElements, eval_tag, ite_eq_left (by rfl), eval_arrayItems] <;> rfl

theorem incremental_array_elements_committed (on : extra .array_elements = true) :
    run (incremental extra) src d .array_elements ctx pos ≠ .fail .miss := by
  cases d with
  | zero => simp [run]
  | succ d =>
    rw [run_incremental_array_elements d on]
    cases h : arrayItemsRest src ctx.mode (emptyArrayItems pos)
        (run (incremental extra) src d .array_element ctx) (src.length - pos + 1) with
    | hit => simp [markReply]
    | fail why =>
      cases why <;> simp [markReply]
      exact arrayItemsRest_committed h

theorem incremental_array_elements_span
    (hit : run (incremental extra) src d .array_elements ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ := by
  have result := incremental_hit_full hit
  cases d with
  | zero => cases result
  | succ d =>
    change eval src (run grammar src d) ctx pos arrayElements = _ at result
    obtain ⟨_, _, inner, _⟩ := eval_tag_hit.mp result
    exact (arrayItems_bounds inner).1

end Spec.TypeScript.Full
