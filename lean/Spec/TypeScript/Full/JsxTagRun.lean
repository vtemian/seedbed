import Spec.TypeScript.Full.JsxWordEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat}

def jsxTagBaseReply (ctx : Context) (pos : Nat) (item : ScanResult) : Reply Node :=
  match jsxWordReply false item with
  | .fail reason => .fail reason
  | .hit name stop tr =>
    let label := if name.kind = .kwThis then "this" else "identifier"
    .hit (.jsxBase ctx name) stop { tr with marks := ⟨.jsx_tag_name, label, pos, stop⟩ :: tr.marks }

def jsxTagNameReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    choiceReply (markReply .jsx_tag_name "namespace" pos (run grammar src d .jsx_namespaced_name ctx pos))
      (choiceReply (markReply .jsx_tag_name "member" pos (run grammar src d .jsx_member_name ctx pos))
        (jsxTagBaseReply ctx pos (scan src pos .jsxTag ctx.mode)))
  else .fail .miss

theorem run_jsx_tag_name (d : Nat) :
    run grammar src (d + 1) .jsx_tag_name ctx pos = jsxTagNameReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos jsxTagName = _
  rw [jsxTagName, eval_choice, eval_tag, eval_ref, eval_choice, eval_tag, eval_ref,
    eval_choice, eval_tag, nameLeaf, eval_tag, jsxTagNameReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode, choiceReply]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
    ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
    ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
    ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
    eval_mapWithContext, eval, eval_jsxIdentifier, eval_mapWithContext, eval_jsxIdentifier,
    jsxTagBaseReply]
  cases jsxWordReply false (scan src pos .jsxTag ctx.mode) with
  | fail reason => cases reason <;> rfl
  | hit name stop tr =>
    by_cases ht : name.kind = .kwThis <;> simp [ht, Node.jsxBase, markReply, choiceReply] <;> rfl

def jsxClosingHit (ctx : Context) (pos : Nat) (left : Token) (name : Node)
    (inner : Derivation) (right : Token) : Reply Node :=
  .hit (Node.inContext ctx ⟨left.span.start, right.span.stop⟩ .jsxClosingElement (.child name .nil))
    right.span.stop ⟨left :: (inner.tokens ++ [right]),
      ⟨.jsx_closing_element, "tag", pos, right.span.stop⟩ :: inner.marks⟩

def jsxClosingFinish (src : Source) (ctx : Context) (pos : Nat) (left : Token) :
    Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit name stop inner =>
    match scan src stop .jsxTag ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok right =>
      if right.kind = .greater then jsxClosingHit ctx pos left name inner right
      else .fail (.syntaxError right.span.start)

def jsxClosingElementReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    match scan src pos .jsxChild ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok left =>
      if left.kind = .lessSlash then
        jsxClosingFinish src ctx pos left
          (cutReply left.span.stop (run grammar src d .jsx_tag_name ctx left.span.stop))
      else .fail .miss
  else .fail .miss

theorem run_jsx_closing_element (d : Nat) :
    run grammar src (d + 1) .jsx_closing_element ctx pos = jsxClosingElementReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos jsxClosingElement = _
  rw [jsxClosingElement, eval_tag, jsxClosingElementReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode, eval_mapWithContext]
  simp only [jsxRight, eval]
  cases scan src pos .jsxChild ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hl : left.kind = .lessSlash
    case neg => simp [hl, markReply]
    simp [hl]
    cases run grammar src d .jsx_tag_name ctx left.span.stop with
    | fail reason => cases reason <;> rfl
    | hit name stop inner =>
      simp only [cutReply, jsxClosingFinish]
      cases hs : scan src stop .jsxTag ctx.mode with
      | error => rfl
      | ok right =>
        by_cases hr : right.kind = .greater
        · simp [hs, hr, markReply, jsxClosingHit, Derivation.append]
        · simp [hr, markReply]

end Spec.TypeScript.Full
