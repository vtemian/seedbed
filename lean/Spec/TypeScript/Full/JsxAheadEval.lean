import Spec.TypeScript.Full.Rules.Update

namespace Spec.TypeScript.Full

open Initial

def jsxAheadTokens (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok left =>
    left.kind == .less &&
      match scan src left.span.stop .normal ctx.mode with
      | .error _ => false
      | .ok next =>
        NameRole.property.accepts next.kind ||
          match scan src left.span.stop .jsxTag ctx.mode with
          | .error _ => false
          | .ok right => right.kind == .greater

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem jsxAhead_result :
    eval src call ctx pos jsxAhead =
      if jsxAheadTokens src ctx pos then .hit () pos {} else .fail .miss := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [jsxAhead, tok, eval, jsxAheadTokens, hs, Failure.speculate]
  | ok left =>
    by_cases hl : left.kind = .less
    · cases hn : scan src left.span.stop .normal ctx.mode with
      | error => simp [jsxAhead, tok, eval, jsxAheadTokens, hs, hl, hn, Failure.speculate]
      | ok next =>
        cases ha : NameRole.property.accepts next.kind with
        | true =>
          simp [jsxAhead, tok, eval, jsxAheadTokens, hs, hl, hn, ha, NameRole.accepts_ne_eof ha,
            jsxEscape]
        | false =>
          cases ht : scan src left.span.stop .jsxTag ctx.mode with
          | error => simp [jsxAhead, tok, eval, jsxAheadTokens, hs, hl, hn, ha, ht, Failure.speculate]
          | ok right =>
            by_cases hr : right.kind = .greater
            · simp [jsxAhead, tok, eval, jsxAheadTokens, hs, hl, hn, ha, ht, hr]
            · simp [jsxAhead, tok, eval, jsxAheadTokens, hs, hl, hn, ha, ht, hr, Failure.speculate]
    · simp [jsxAhead, tok, eval, jsxAheadTokens, hs, hl, Failure.speculate]

theorem jsxAhead_hit_iff :
    eval src call ctx pos jsxAhead = .hit () stop tr ↔
      jsxAheadTokens src ctx pos = true ∧ stop = pos ∧ tr = {} := by
  rw [jsxAhead_result]
  cases jsxAheadTokens src ctx pos <;> simp [eq_comm]

theorem jsxAhead_miss_iff :
    eval src call ctx pos jsxAhead = .fail .miss ↔ jsxAheadTokens src ctx pos = false := by
  rw [jsxAhead_result]
  cases jsxAheadTokens src ctx pos <;> simp

variable {left next right : Token}

theorem jsxAhead_name (hs : scan src pos .normal ctx.mode = .ok left) (hl : left.kind = .less)
    (hn : scan src left.span.stop .normal ctx.mode = .ok next)
    (ha : NameRole.property.accepts next.kind = true) :
    eval src call ctx pos jsxAhead = .hit () pos {} := by
  simp [jsxAhead_result, jsxAheadTokens, hs, hl, hn, ha]

theorem jsxAhead_greater (hs : scan src pos .normal ctx.mode = .ok left) (hl : left.kind = .less)
    (hn : scan src left.span.stop .normal ctx.mode = .ok next)
    (ht : scan src left.span.stop .jsxTag ctx.mode = .ok right) (hr : right.kind = .greater) :
    eval src call ctx pos jsxAhead = .hit () pos {} := by
  simp [jsxAhead_result, jsxAheadTokens, hs, hl, hn, ht, hr]

end Spec.TypeScript.Full
