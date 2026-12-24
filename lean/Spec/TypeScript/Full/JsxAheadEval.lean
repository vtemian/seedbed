import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Rules.Update

namespace Spec.TypeScript.Full

open Initial

def jsxAheadTokens (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok left =>
    left.kind == .less &&
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal with
      | .error _ => false
      | .ok next =>
        NameRole.property.accepts next.kind ||
          match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .jsxTag with
          | .error _ => false
          | .ok right => right.kind == .greater

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem jsxAhead_result :
    Doc.eval src.entry src.bytes call ctx pos jsxAhead =
      if jsxAheadTokens src ctx pos then .hit () pos {} else .fail .miss := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [jsxAhead, tok, Doc.eval, jsxAheadTokens, hs, Failure.speculate]
  | ok left =>
    by_cases hl : left.kind = .less
    · cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal with
      | error => simp [jsxAhead, tok, Doc.eval, jsxAheadTokens, hs, hl, hn, Failure.speculate]
      | ok next =>
        cases ha : NameRole.property.accepts next.kind with
        | true =>
          simp [jsxAhead, tok, Doc.eval, jsxAheadTokens, hs, hl, hn, ha, NameRole.accepts_ne_eof ha,
            jsxEscape]
        | false =>
          cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .jsxTag with
          | error => simp [jsxAhead, tok, Doc.eval, jsxAheadTokens, hs, hl, hn, ha, ht, Failure.speculate]
          | ok right =>
            by_cases hr : right.kind = .greater
            · simp [jsxAhead, tok, Doc.eval, jsxAheadTokens, hs, hl, hn, ha, ht, hr]
            · simp [jsxAhead, tok, Doc.eval, jsxAheadTokens, hs, hl, hn, ha, ht, hr, Failure.speculate]
    · simp [jsxAhead, tok, Doc.eval, jsxAheadTokens, hs, hl, Failure.speculate]

theorem jsxAhead_hit_iff :
    Doc.eval src.entry src.bytes call ctx pos jsxAhead = .hit () stop tr ↔
      jsxAheadTokens src ctx pos = true ∧ stop = pos ∧ tr = {} := by
  rw [jsxAhead_result]
  cases jsxAheadTokens src ctx pos <;> simp [eq_comm]

theorem jsxAhead_miss_iff :
    Doc.eval src.entry src.bytes call ctx pos jsxAhead = .fail .miss ↔ jsxAheadTokens src ctx pos = false := by
  rw [jsxAhead_result]
  cases jsxAheadTokens src ctx pos <;> simp

variable {left next right : Token}

theorem jsxAhead_name (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left) (hl : left.kind = .less)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal = .ok next)
    (ha : NameRole.property.accepts next.kind = true) :
    Doc.eval src.entry src.bytes call ctx pos jsxAhead = .hit () pos {} := by
  simp [jsxAhead_result, jsxAheadTokens, hs, hl, hn, ha]

theorem jsxAhead_greater (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left) (hl : left.kind = .less)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal = .ok next)
    (ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .jsxTag = .ok right) (hr : right.kind = .greater) :
    Doc.eval src.entry src.bytes call ctx pos jsxAhead = .hit () pos {} := by
  simp [jsxAhead_result, jsxAheadTokens, hs, hl, hn, ht, hr]

end Spec.TypeScript.Full
