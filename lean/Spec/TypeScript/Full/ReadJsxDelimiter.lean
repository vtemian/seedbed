import Spec.TypeScript.Full.JsxFragmentRun
import Spec.TypeScript.Full.ReadCombinators

namespace Spec.TypeScript.Full.Read

open Initial

section

variable {r : Rule} {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_jsxStartAt (goal : Goal) (kind : TokenKind) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (jsxStartAt goal kind) =
      if ctx.flags.jsxEntry.goal == goal then Doc.eval (owner := r) src.entry src.bytes call ctx pos (.tok goal kind)
      else .fail .miss := by
  simp only [jsxStartAt, Doc.eval]
  by_cases hg : (ctx.flags.jsxEntry.goal == goal) = true
  · simp only [hg, ↓reduceIte]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
    | error => rfl
    | ok t =>
      by_cases h : t.kind = kind ∧ t.kind ≠ .eof
      · simp only [ite_eq_left h]
        rfl
      · simp only [ite_eq_right h]
  · rw [ite_eq_right hg, ite_eq_right hg]

private theorem choice_miss (x : Reply Token) : choiceReply x (.fail .miss) = x := by
  cases x with
  | hit => rfl
  | fail f => cases f <;> rfl

theorem eval_jsxStart (kind : TokenKind) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (jsxStart kind) =
      Doc.eval (owner := r) src.entry src.bytes call ctx pos (.tok ctx.flags.jsxEntry.goal kind) := by
  rw [jsxStart, Doc.eval_choice, Doc.eval_choice, Read.eval_jsxStartAt (src := src),
    Read.eval_jsxStartAt (src := src), Read.eval_jsxStartAt (src := src)]
  cases h : ctx.flags.jsxEntry <;> simp [JsxEntry.goal, choice_miss] <;> rfl

end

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
