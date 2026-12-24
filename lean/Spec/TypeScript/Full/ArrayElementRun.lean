import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SpreadRun

namespace Spec.TypeScript.Full

open Initial

def spreadChoice (r : Rule) (pos : Nat) (spread assignment : Reply Node) : Reply Node :=
  choiceReply (markReply r "spread" pos spread) (markReply r "assignment" pos assignment)

def arrayElementReply (src : Read.Input) (ctx : Context) (pos : Nat) (spread assignment : Reply Node) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .comma then
      .hit (Node.inContext ctx ⟨pos, pos⟩ .omittedExpression .nil) t.span.stop
        ⟨[t], [⟨.array_element, "elision", pos, t.span.stop⟩]⟩
    else spreadChoice .array_element pos spread assignment

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d stop : Nat} {extra : Rule → Bool}
  {tr : Derivation} {node : Node} {items : Items Node}

theorem eval_arrayElement :
    Doc.eval src.entry src.bytes call ctx pos arrayElement =
      arrayElementReply src ctx pos (call .spread_element ctx pos)
        (call .assignment_expression (ctx.enter .freshAssignment) pos) := by
  rw [arrayElement, Doc.eval_choice, elision, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_mapWithContext, Doc.eval, Doc.eval_here, arrayElementReply]
  rw [Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_within, Doc.eval_ref]
  simp only [tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hc : t.kind = .comma <;> simp [hc, choiceReply, markReply, Derivation.append, spreadChoice]

theorem run_incremental_array_element (d : Nat) (on : extra .array_element = true) :
    Read.run (incremental extra) src (d + 1) .array_element ctx pos =
      arrayElementReply src ctx pos (Read.run (incremental extra) src d .spread_element ctx pos)
        (Read.run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment) pos) := by
  rw [Read.incremental_step (body := arrayElement) on rfl (by decide), Read.eval]
  exact eval_arrayElement (src := src) (call := Read.run (incremental extra) src d)

theorem run_incremental_argument (d : Nat) (on : extra .argument = true) :
    Read.run (incremental extra) src (d + 1) .argument ctx pos =
      spreadChoice .argument pos
        (Read.run (incremental extra) src d .spread_element ((ctx.enter .allowIn).enter .expression) pos)
        (Read.run (incremental extra) src d .assignment_expression ((ctx.enter .allowIn).enter .expression) pos) := by
  rw [Read.incremental_step (body := argument) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos argument = _
  simp only [argument, Doc.eval_within, Doc.eval_choice, Doc.eval_tag, Doc.eval_ref]
  rfl

theorem spreadChoice_not_omitted {r : Rule} {other : Context}
    (hit : spreadChoice r pos (Read.run (incremental extra) src d .spread_element ctx pos)
      (Read.run (incremental extra) src d .assignment_expression other pos) = .hit node stop tr) :
    node.kind ≠ .omittedExpression := by
  unfold spreadChoice at hit
  cases hs : Read.run (incremental extra) src d .spread_element ctx pos with
  | hit v q first =>
    rw [hs] at hit
    cases hit
    exact incremental_spread_not_omitted hs
  | fail why =>
    cases why <;> simp [hs, choiceReply, markReply] at hit
    cases ha : Read.run (incremental extra) src d .assignment_expression other pos with
    | fail => simp [ha] at hit
    | hit v q first =>
      rw [ha] at hit
      cases hit
      exact incremental_assignment_not_omitted ha

theorem arrayElement_omitted_iff (enabled : extra .array_element = true)
    (hit : Read.run (incremental extra) src (d + 1) .array_element ctx pos = .hit node stop tr) :
    node.kind = .omittedExpression ↔
      ∃ t : Token, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .comma ∧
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
      simp [spreadChoice_not_omitted hit, hs, hc]

theorem arrayElementsProgress :
    ArrayProgress src (Read.run (incremental extra) src d .array_element ctx) := by
  intro p v q first valid hit
  exact Read.incremental_progress (r := .array_element) rfl valid hit

theorem run_incremental_array_elements (d : Nat) (on : extra .array_elements = true) :
    Read.run (incremental extra) src (d + 1) .array_elements ctx pos =
      markReply .array_elements "list" pos
        (arrayItemsRest src ctx.mode (emptyArrayItems pos)
          (Read.run (incremental extra) src d .array_element ctx) (src.bytes.length - pos + 1)) := by
  rw [Read.incremental_step (body := arrayElements) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos arrayElements = _
  rw [arrayElements, Doc.eval_tag, ite_eq_left (by rfl), eval_arrayItems (src := src)]
  rfl

theorem incremental_array_elements_committed (on : extra .array_elements = true) :
    Read.run (incremental extra) src d .array_elements ctx pos ≠ .fail .miss := by
  cases d with
  | zero => simp [Read.run]
  | succ d =>
    rw [run_incremental_array_elements d on]
    cases h : arrayItemsRest src ctx.mode (emptyArrayItems pos)
        (Read.run (incremental extra) src d .array_element ctx) (src.bytes.length - pos + 1) with
    | hit => simp [markReply]
    | fail why =>
      cases why <;> simp [markReply]
      exact arrayItemsRest_committed h

theorem incremental_array_elements_span
    (hit : Read.run (incremental extra) src d .array_elements ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ := by
  have result := incremental_hit_full hit
  cases d with
  | zero => cases result
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos arrayElements = _ at result
    obtain ⟨_, _, inner, _⟩ := Doc.eval_tag_hit.mp result
    exact (arrayItems_bounds inner).1

end Spec.TypeScript.Full
