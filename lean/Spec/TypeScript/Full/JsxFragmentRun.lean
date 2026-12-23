import Spec.TypeScript.Full.JsxOpeningEval

namespace Spec.TypeScript.Full

open Initial

def jsxDelimiterHit (ctx : Context) (pos : Nat) (closing : Bool) (left right : Token) :
    Reply Node :=
  let span : Span := ⟨left.span.start, right.span.stop⟩
  if closing then
    .hit (Node.inContext ctx span .jsxClosingFragment .nil) right.span.stop
      ⟨[left, right], [⟨.jsx_closing_fragment, "close", pos, right.span.stop⟩]⟩
  else
    .hit (Node.inContext ctx span .jsxOpeningFragment .nil) right.span.stop
      ⟨[left, right], [⟨.jsx_opening_fragment, "open", pos, right.span.stop⟩]⟩

def jsxDelimiterReply (src : Source) (ctx : Context) (pos : Nat) (closing : Bool) :
    Reply Node :=
  if ctx.mode = .tsx then
    match scan src pos (if closing then .jsxChild else ctx.flags.jsxEntry.goal) ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok left =>
      if left.kind = (if closing then .lessSlash else .less) then
        match scan src left.span.stop .jsxTag ctx.mode with
        | .error e => .fail (.lexical e)
        | .ok right =>
          if right.kind = .greater then jsxDelimiterHit ctx pos closing left right
          else if closing then .fail (.syntaxError right.span.start)
          else .fail .miss
      else .fail .miss
  else .fail .miss

variable {src : Source} {ctx : Context} {pos : Nat}

theorem run_jsx_opening_fragment (d : Nat) :
    run grammar src (d + 1) .jsx_opening_fragment ctx pos = jsxDelimiterReply src ctx pos false := by
  change eval src (run grammar src d) ctx pos jsxOpeningFragment = _
  rw [jsxOpeningFragment, eval_tag, jsxDelimiterReply]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm,
    eval_mapWithContext, eval, eval_jsxStart]
  simp only [eval, Bool.false_eq_true, ↓reduceIte]
  cases scan src pos ctx.flags.jsxEntry.goal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hl : left.kind = .less
    case neg => simp [hl, markReply]
    simp [hl]
    cases scan src left.span.stop .jsxTag ctx.mode with
    | error => rfl
    | ok right =>
      by_cases hr : right.kind = .greater <;> simp [hr, markReply] <;> rfl

theorem run_jsx_closing_fragment (d : Nat) :
    run grammar src (d + 1) .jsx_closing_fragment ctx pos = jsxDelimiterReply src ctx pos true := by
  change eval src (run grammar src d) ctx pos jsxClosingFragment = _
  rw [jsxClosingFragment, eval_tag, jsxDelimiterReply]
  by_cases hm : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, hm]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm,
    eval_mapWithContext]
  simp only [jsxRight, eval, ↓reduceIte]
  cases scan src pos .jsxChild ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hl : left.kind = .lessSlash
    case neg => simp [hl, markReply]
    simp [hl]
    cases hs : scan src left.span.stop .jsxTag ctx.mode with
    | error => rfl
    | ok right =>
      by_cases hr : right.kind = .greater <;> simp [hs, hr, markReply] <;> rfl

end Spec.TypeScript.Full
