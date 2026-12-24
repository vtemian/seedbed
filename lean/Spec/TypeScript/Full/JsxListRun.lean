import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start d : Nat}
  {extra : Rule → Bool} {v : Node} {stop : Nat} {tr : Derivation}

theorem jsxAttributeItem_progress (lo : pos ≤ src.bytes.length)
    (hit : jsxAttributeItem (Read.run (incremental extra) src d) ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  unfold jsxAttributeItem at hit
  cases h : Read.run (incremental extra) src d .jsx_spread_attribute ctx pos with
  | hit =>
    rw [h] at hit
    cases hit
    exact Read.incremental_progress (r := .jsx_spread_attribute) rfl lo h
  | fail why =>
    rw [h] at hit
    cases why <;> first | exact Read.incremental_progress (r := .jsx_attribute) rfl lo hit | cases hit

theorem jsxItems_succ {read : Nat → Reply Node} (xs : List Node) (fuel : Nat)
    (progress : ∀ {n q trace}, read pos = .hit n q trace → pos < q) :
    jsxItems read start pos xs (fuel + 1) =
      match read pos with
      | .fail .miss => .hit ⟨⟨start, pos⟩, xs, false⟩ pos {}
      | .fail why => .fail why
      | .hit n q trace => prependReply trace (jsxItems read start q (xs ++ [n]) fuel) :=
  decoratorRest_succ _ _ _ _ _ progress

theorem run_incremental_jsx_attributes (d : Nat) (on : extra .jsx_attributes = true) :
    Read.run (incremental extra) src (d + 1) .jsx_attributes ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_attributes "list" pos (jsxMapAttributes ctx
          (jsxItems (jsxAttributeItem (Read.run (incremental extra) src d) ctx)
            pos pos [] (src.bytes.length - pos + 1)))
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxAttributes) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxAttributes = _
  rw [jsxAttributes, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [Doc.eval_mapWithContext, Doc.eval_seq, Doc.eval_ref, Doc.eval_here, Doc.eval_many, Doc.eval_choice,
    bindReply_assoc, bindReply_pure, jsxItems, decoratorRest]
  unfold jsxAttributeItem
  let read := Read.run (incremental extra) src d
  cases gather (fun p => choiceReply (read .jsx_spread_attribute ctx p) (read .jsx_attribute ctx p))
    pos (src.bytes.length - pos + 1) <;> simp [bindReply, Derivation.append, jsxMapAttributes, jsxProperties]

theorem run_incremental_jsx_children (d : Nat) (on : extra .jsx_children = true) :
    Read.run (incremental extra) src (d + 1) .jsx_children ctx pos =
      if ctx.mode = .tsx then
        markReply .jsx_children "list" pos
          (jsxItems (Read.run (incremental extra) src d .jsx_child ctx)
            pos pos [] (src.bytes.length - pos + 1))
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxChildren) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxChildren = _
  rw [jsxChildren, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  simp only [Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_here, Doc.eval_many, bindReply_assoc,
    bindReply_pure, jsxItems, decoratorRest]
  cases gather (Read.run (incremental extra) src d .jsx_child ctx) pos (src.bytes.length - pos + 1) <;>
    simp [bindReply, Derivation.append]

end Spec.TypeScript.Full
