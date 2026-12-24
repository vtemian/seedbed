import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.JsxListRun
import Spec.TypeScript.Full.JsxSpreadRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem past_error (ctx : Context) (g : Goal) (past : src.bytes.length < pos) :
    ∃ e, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos g = .error e := by
  cases h : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos g with
  | error e => exact ⟨_, rfl⟩
  | ok t =>
    have bounds := (Read.scan_valid (src := src) h).1.1.bounds
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans bounds.1 bounds.2) past)

def jsxReadItem (attributes : Bool) (call : Call Value) (ctx : Context) (p : Nat) : Reply Node :=
  if attributes then jsxAttributeItem call ctx p else call .jsx_child ctx p

theorem jsxReadItem_bound (attributes : Bool) (tsx : ctx.mode = .tsx)
    (spread : extra .jsx_spread_attribute = true) (dots : extra .jsx_spread_child = true)
    (child : extra .jsx_child = true)
    (passes : match jsxReadItem attributes (Read.run (incremental extra) src d) ctx pos with
      | .fail .miss | .hit .. => True
      | _ => False) : pos ≤ src.bytes.length := by
  apply Classical.byContradiction
  intro bad
  have past := Nat.lt_of_not_ge bad
  cases d with
  | zero => cases attributes <;> exact passes
  | succ d =>
    cases attributes
    · obtain ⟨e, hs⟩ := past_error ctx .jsxChild past
      rw [jsxReadItem, ite_eq_right (by decide), run_incremental_jsx_child d child, ite_eq_left tsx,
        jsxChildRead] at passes
      by_cases good : (ctx.flags.jsxEntry.goal == .jsxChild) = true
      · simp only [ite_eq_left good, hs] at passes
      rw [ite_eq_right good] at passes
      cases d with
      | zero => exact passes
      | succ d =>
        simp only [run_incremental_jsx_spread_child d dots, ite_eq_left tsx, jsxLeft, jsxToken,
          ↓reduceIte, hs, bindReply, choiceReply, markReply] at passes
    · obtain ⟨e, hs⟩ := past_error ctx .normal past
      simp only [jsxReadItem, ↓reduceIte, jsxAttributeItem,
        run_incremental_jsx_spread_attribute d spread, ite_eq_left tsx, importToken, hs, bindReply,
        choiceReply, markReply] at passes

theorem jsxReadItem_progress {v : Node} {stop : Nat} {tr : Derivation}
    (attributes : Bool) (tsx : ctx.mode = .tsx)
    (spread : extra .jsx_spread_attribute = true) (dots : extra .jsx_spread_child = true)
    (child : extra .jsx_child = true)
    (hit : jsxReadItem attributes (Read.run (incremental extra) src d) ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  have limit := jsxReadItem_bound (src := src) (d := d) (pos := pos) attributes tsx spread dots child
    (by rw [hit]; trivial)
  cases attributes
  · exact Read.incremental_progress (r := .jsx_child) rfl limit hit
  · exact jsxAttributeItem_progress limit hit

end Spec.TypeScript.Full
