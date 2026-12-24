import Spec.TypeScript.Full.JsxFragmentRun
import Spec.TypeScript.Full.ReadJsxEntry

namespace Spec.TypeScript.Full.Read

open Initial

def jsxDelimiterReply (src : Input) (ctx : Context) (pos : Nat) (closing : Bool) :
    Reply Node :=
  if ctx.mode = .tsx then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos (if closing then .jsxChild else ctx.flags.jsxEntry.goal) with
    | .error e => .fail (.lexical e)
    | .ok left =>
      if left.kind = (if closing then .lessSlash else .less) then
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .jsxTag with
        | .error e => .fail (.lexical e)
        | .ok right =>
          if right.kind = .greater then jsxDelimiterHit ctx pos closing left right
          else if closing then .fail (.syntaxError right.span.start)
          else .fail .miss
      else .fail .miss
  else .fail .miss

variable {src : Input} {ctx : Context} {pos : Nat}

theorem run_jsx_opening_fragment (d : Nat) :
    Read.run grammar src (d + 1) .jsx_opening_fragment ctx pos = jsxDelimiterReply src ctx pos false := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxOpeningFragment = _
  rw [jsxOpeningFragment, Doc.eval_tag, jsxDelimiterReply]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm,
    Doc.eval_mapWithContext, Doc.eval, Read.eval_jsxStart (src := src)]
  simp only [Doc.eval, Bool.false_eq_true, ↓reduceIte]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos ctx.flags.jsxEntry.goal with
  | error => rfl
  | ok left =>
    by_cases hl : left.kind = .less
    case neg => simp [hl, markReply]
    simp [hl]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .jsxTag with
    | error => rfl
    | ok right =>
      by_cases hr : right.kind = .greater <;> simp [hr, markReply] <;> rfl

theorem run_jsx_closing_fragment (d : Nat) :
    Read.run grammar src (d + 1) .jsx_closing_fragment ctx pos = jsxDelimiterReply src ctx pos true := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxClosingFragment = _
  rw [jsxClosingFragment, Doc.eval_tag, jsxDelimiterReply]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm,
    Doc.eval_mapWithContext]
  simp only [jsxRight, Doc.eval, ↓reduceIte]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild with
  | error => rfl
  | ok left =>
    by_cases hl : left.kind = .lessSlash
    case neg => simp [hl, markReply]
    simp [hl]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .jsxTag with
    | error => rfl
    | ok right =>
      by_cases hr : right.kind = .greater <;> simp [hs, hr, markReply] <;> rfl

end Spec.TypeScript.Full.Read
