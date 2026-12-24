import Spec.TypeScript.Full.JsxAttributeEval
import Spec.TypeScript.Full.JsxPairEval
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.DecoratorListRun

namespace Spec.TypeScript.Full

open Initial

def jsxToken (src : Source) (ctx : Context) (p : Nat) (g : Goal) (k : TokenKind) : Reply Token :=
  match scan src p g ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = k then .hit t t.span.stop {tokens := [t]} else .fail .miss

def jsxContinue (ctx : Context) (call : Call Value) (owner : Rule) (pos : Nat) : Reply Node :=
  choiceReply (markReply owner "expression" pos (call .jsx_expression ctx pos))
    (choiceReply (markReply owner "fragment" pos (call .jsx_fragment ctx pos))
      (markReply owner "element" pos (call .jsx_element ctx pos)))

def jsxValueRead (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) : Reply Node :=
  match scan src pos .jsxAttribute ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .stringLiteral then
      .hit (Node.inContext ctx t.span .stringLiteral (stringFields t)) t.span.stop
        ⟨[t], [⟨.jsx_attribute_value, "string", pos, t.span.stop⟩]⟩
    else jsxContinue ctx call .jsx_attribute_value pos

def jsxTextValue (ctx : Context) (pos : Nat) (t : Token) (white : Bool) : Reply Node :=
  .hit (Node.inContext ctx t.span .jsxText (.derived (.flag white .nil))) t.span.stop
    ⟨[t], [⟨.jsx_child, if white then "whitespace" else "text", pos, t.span.stop⟩]⟩

def jsxChildRead (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) : Reply Node :=
  let rest := choiceReply (markReply .jsx_child "spread" pos (call .jsx_spread_child ctx pos))
    (jsxContinue ctx call .jsx_child pos)
  if ctx.flags.jsxEntry.goal == .jsxChild then
    match scan src pos .jsxChild ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .jsxText then jsxTextValue ctx pos t false
      else if t.kind = .jsxTextAllWhiteSpaces then jsxTextValue ctx pos t true
      else rest
  else rest

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}
  {r : Rule} {g : Goal} {k : TokenKind}

theorem eval_jsxToken (ne : k ≠ .eof) :
    eval (owner := r) src call ctx pos (.tok g k) = jsxToken src ctx pos g k := by
  rw [eval, jsxToken]
  cases scan src pos g ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = k
    · simp [h, ne]
    · simp [h]

theorem jsxToken_hit {t : Token} {q : Nat} {tr : Derivation}
    (hit : jsxToken src ctx pos g k = .hit t q tr) :
    scan src pos g ctx.mode = .ok t ∧ t.kind = k ∧ q = t.span.stop ∧ tr = {tokens := [t]} := by
  unfold jsxToken at hit
  split at hit <;> grind

theorem run_incremental_jsx_attribute_value (d : Nat) (on : extra .jsx_attribute_value = true) :
    run (incremental extra) src (d + 1) .jsx_attribute_value ctx pos =
      if ctx.mode = .tsx then jsxValueRead src ctx (run (incremental extra) src d) pos
      else .fail .miss := by
  rw [run, incremental_step (body := jsxAttributeValue) on rfl]
  change eval src (run (incremental extra) src d) ctx pos jsxAttributeValue = _
  unfold jsxAttributeValue stringLeaf Leaf.form
  by_cases hm : ctx.mode = .tsx
  case neg =>
    simp only [eval_choice, eval_tag]
    simp [enabled, Rule.alts, group, hm, choiceReply]
  simp only [eval_choice, eval_tag, eval_ref, eval_mapWithContext, eval_jsxToken
    (by decide : TokenKind.stringLiteral ≠ .eof), jsxValueRead, jsxToken, jsxContinue]
  simp [enabled, Rule.alts, group, hm]
  cases scan src pos .jsxAttribute .tsx with
  | error => rfl
  | ok t => by_cases ht : t.kind = .stringLiteral <;> simp [ht, choiceReply, markReply]

theorem run_incremental_jsx_child (d : Nat) (on : extra .jsx_child = true) :
    run (incremental extra) src (d + 1) .jsx_child ctx pos =
      if ctx.mode = .tsx then jsxChildRead src ctx (run (incremental extra) src d) pos
      else .fail .miss := by
  rw [run, incremental_step (body := jsxChild) on rfl]
  change eval src (run (incremental extra) src d) ctx pos jsxChild = _
  unfold jsxChild jsxTextChild
  by_cases hm : ctx.mode = .tsx
  case neg =>
    simp only [eval_choice, eval_tag]
    simp [enabled, Rule.alts, group, hm, choiceReply]
  simp only [eval_choice, eval_tag, eval_ref, eval_mapWithContext, eval_jsxStartAt,
    eval_jsxToken (by decide : TokenKind.jsxText ≠ .eof),
    eval_jsxToken (by decide : TokenKind.jsxTextAllWhiteSpaces ≠ .eof), jsxChildRead,
    jsxToken, jsxContinue]
  simp [enabled, Rule.alts, group, hm]
  by_cases goal : ctx.flags.jsxEntry.goal = .jsxChild
  case neg => simp only [ite_eq_right goal]; rfl
  simp only [ite_eq_left goal]
  cases scan src pos .jsxChild .tsx with
  | error => rfl
  | ok t =>
    by_cases ht : t.kind = .jsxText
    · simp only [ite_eq_left ht]; rfl
    simp only [ite_eq_right ht]
    by_cases hw : t.kind = .jsxTextAllWhiteSpaces
    · simp only [ite_eq_left hw]; rfl
    · simp only [ite_eq_right hw]; rfl

end Spec.TypeScript.Full
