import Spec.TypeScript.Full.JsxTagRun
import Spec.TypeScript.Full.ReadJsxWord

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos : Nat}

def jsxTagNameReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    choiceReply (markReply .jsx_tag_name "namespace" pos (Read.run grammar src d .jsx_namespaced_name ctx pos))
      (choiceReply (markReply .jsx_tag_name "member" pos (Read.run grammar src d .jsx_member_name ctx pos))
        (jsxTagBaseReply ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag)))
  else .fail .miss

theorem run_jsx_tag_name (d : Nat) :
    Read.run grammar src (d + 1) .jsx_tag_name ctx pos = jsxTagNameReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxTagName = _
  rw [jsxTagName, Doc.eval_choice, Doc.eval_tag, Doc.eval_ref,
    Doc.eval_choice, Doc.eval_tag, Doc.eval_ref,
    Doc.eval_choice, Doc.eval_tag, nameLeaf, Doc.eval_tag, jsxTagNameReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode, choiceReply]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
    ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
    ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
    ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
    Doc.eval_mapWithContext, Doc.eval, Read.eval_jsxIdentifier (src := src),
    Doc.eval_mapWithContext, Read.eval_jsxIdentifier (src := src),
    jsxTagBaseReply]
  cases jsxWordReply false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag) with
  | fail reason => cases reason <;> rfl
  | hit name stop tr =>
    by_cases ht : name.kind = .kwThis <;> simp [ht, Node.jsxBase, markReply, choiceReply] <;> rfl

def jsxClosingFinish (src : Input) (ctx : Context) (pos : Nat) (left : Token) :
    Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit name stop inner =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .jsxTag with
    | .error e => .fail (.lexical e)
    | .ok right =>
      if right.kind = .greater then jsxClosingHit ctx pos left name inner right
      else .fail (.syntaxError right.span.start)

def jsxClosingElementReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild with
    | .error e => .fail (.lexical e)
    | .ok left =>
      if left.kind = .lessSlash then
        jsxClosingFinish src ctx pos left
          (cutReply left.span.stop (Read.run grammar src d .jsx_tag_name ctx left.span.stop))
      else .fail .miss
  else .fail .miss

theorem run_jsx_closing_element (d : Nat) :
    Read.run grammar src (d + 1) .jsx_closing_element ctx pos = jsxClosingElementReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxClosingElement = _
  rw [jsxClosingElement, Doc.eval_tag, jsxClosingElementReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode, Doc.eval_mapWithContext]
  simp only [jsxRight, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild with
  | error => rfl
  | ok left =>
    by_cases hl : left.kind = .lessSlash
    case neg => simp [hl, markReply]
    simp [hl]
    cases Read.run grammar src d .jsx_tag_name ctx left.span.stop with
    | fail reason => cases reason <;> rfl
    | hit name stop inner =>
      simp only [cutReply, jsxClosingFinish]
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .jsxTag with
      | error => rfl
      | ok right =>
        by_cases hr : right.kind = .greater
        · simp [hs, hr, markReply, jsxClosingHit, Derivation.append]
        · simp [hr, markReply]

end Spec.TypeScript.Full.Read
