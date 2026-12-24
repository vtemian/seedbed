import Spec.TypeScript.Full.JsxAttributeRun

namespace Spec.TypeScript.Full

open Initial

def jsxAttributeItem (call : Call Value) (ctx : Context) (p : Nat) : Reply Node :=
  choiceReply (call .jsx_spread_attribute ctx p) (call .jsx_attribute ctx p)

def jsxProperties (ctx : Context) (xs : Items Node) : Node :=
  .inContext ctx ⟨(xs.values.head?.map (·.span.start)).getD xs.span.start, xs.span.stop⟩
    .jsxAttributes (.many xs .nil)

def jsxItems (read : Nat → Reply Node) (start pos : Nat) (values : List Node)
    (fuel : Nat) : Reply (Items Node) := decoratorRest read start pos values fuel

def jsxMapAttributes (ctx : Context) : Reply (Items Node) → Reply Node
  | .fail why => .fail why
  | .hit xs q tr => .hit (jsxProperties ctx xs) q tr

variable {src : Source} {call : Call Value} {ctx : Context} {pos start d : Nat}
  {extra : Rule → Bool} {v : Node} {stop : Nat} {tr : Derivation}

theorem jsxAttributeItem_progress (lo : pos ≤ src.length)
    (hit : jsxAttributeItem (run (incremental extra) src d) ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold jsxAttributeItem at hit
  cases h : run (incremental extra) src d .jsx_spread_attribute ctx pos with
  | hit =>
    rw [h] at hit
    cases hit
    exact incremental_progress (r := .jsx_spread_attribute) rfl lo h
  | fail why =>
    rw [h] at hit
    cases why <;> first | exact incremental_progress (r := .jsx_attribute) rfl lo hit | cases hit

theorem jsxItems_succ {read : Nat → Reply Node} (xs : List Node) (fuel : Nat)
    (progress : ∀ {n q trace}, read pos = .hit n q trace → pos < q) :
    jsxItems read start pos xs (fuel + 1) =
      match read pos with
      | .fail .miss => .hit ⟨⟨start, pos⟩, xs, false⟩ pos {}
      | .fail why => .fail why
      | .hit n q trace => prependReply trace (jsxItems read start q (xs ++ [n]) fuel) :=
  decoratorRest_succ _ _ _ _ _ progress

theorem run_incremental_jsx_attributes (d : Nat) (on : extra .jsx_attributes = true) :
    run (incremental extra) src (d + 1) .jsx_attributes ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_attributes "list" pos (jsxMapAttributes ctx
          (jsxItems (jsxAttributeItem (run (incremental extra) src d) ctx)
            pos pos [] (src.length - pos + 1)))
      else .fail .miss := by
  rw [run, incremental_step (body := jsxAttributes) on rfl]
  change eval src (run (incremental extra) src d) ctx pos jsxAttributes = _
  rw [jsxAttributes, eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [eval_mapWithContext, eval_seq, eval_ref, eval_here, eval_many, eval_choice,
    bindReply_assoc, bindReply_pure, jsxItems, decoratorRest]
  unfold jsxAttributeItem
  let read := run (incremental extra) src d
  cases gather (fun p => choiceReply (read .jsx_spread_attribute ctx p) (read .jsx_attribute ctx p))
    pos (src.length - pos + 1) <;> simp [bindReply, Derivation.append, jsxMapAttributes, jsxProperties]

theorem run_incremental_jsx_children (d : Nat) (on : extra .jsx_children = true) :
    run (incremental extra) src (d + 1) .jsx_children ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_children "list" pos
          (jsxItems (run (incremental extra) src d .jsx_child ctx)
            pos pos [] (src.length - pos + 1))
      else .fail .miss := by
  rw [run, incremental_step (body := jsxChildren) on rfl]
  change eval src (run (incremental extra) src d) ctx pos jsxChildren = _
  rw [jsxChildren, eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [eval_map, eval_seq, eval_ref, eval_here, eval_many, bindReply_assoc,
    bindReply_pure, jsxItems, decoratorRest]
  cases gather (run (incremental extra) src d .jsx_child ctx) pos (src.length - pos + 1) <;>
    simp [bindReply, Derivation.append]

end Spec.TypeScript.Full
