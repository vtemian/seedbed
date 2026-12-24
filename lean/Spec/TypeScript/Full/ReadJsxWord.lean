import Spec.TypeScript.Full.JsxWordEval
import Spec.TypeScript.Full.ReadCombinators

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_jsxIdentifier {r : Rule} :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos jsxIdentifier =
      jsxWordReply false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag) := by
  rw [jsxIdentifier, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag with
  | error => rfl
  | ok t =>
    by_cases h : NameRole.property.accepts t.kind = true
    · simp [jsxWordReply, jsxEscape, h, NameRole.accepts_ne_eof h]
    · simp [jsxWordReply, h]

def jsxNamespacedNameReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    match jsxWordReply false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag) with
    | .fail reason => .fail reason
    | .hit ns _ _ =>
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes ns.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok colon =>
        if colon.kind = .colon then
          match jsxWordReply true (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes colon.span.stop .jsxTag) with
          | .fail reason => .fail reason
          | .hit name _ _ => jsxNamespaceHit ctx pos ns colon name
        else .fail .miss
  else .fail .miss

theorem run_jsx_namespaced_name (d : Nat) :
    Read.run grammar src (d + 1) .jsx_namespaced_name ctx pos =
      jsxNamespacedNameReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxNamespacedName = _
  rw [jsxNamespacedName, Doc.eval_tag, jsxNamespacedNameReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
    Doc.eval_mapWithContext, Doc.eval, Read.eval_jsxIdentifier (src := src)]
  cases hs : jsxWordReply false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag) with
  | fail => rfl
  | hit ns q first =>
    obtain ⟨_, rfl, rfl⟩ := jsxWordReply_hit hs
    dsimp only
    rw [Doc.eval, tok, Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes ns.span.stop .normal with
    | error => rfl
    | ok colon =>
      by_cases hc : colon.kind = .colon
      · have hn : colon.kind ≠ .eof := by rw [hc]; decide
        simp only [ite_eq_left (And.intro hc hn), ite_eq_left hc, jsxIdentifier, Doc.eval]
        cases hn' : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes colon.span.stop .jsxTag with
        | error => rfl
        | ok name =>
          by_cases h : NameRole.property.accepts name.kind = true
          · simp only [hn', jsxWordReply, ite_eq_left h,
              ite_eq_left (And.intro h (NameRole.accepts_ne_eof h)), jsxEscape,
              show (Goal.jsxTag == .jsxTag) = true by rfl, Bool.true_and]
            cases (name.flags.fixed || name.flags.braced) <;> rfl
          · simp [jsxWordReply, h, markReply]
      · simp [hc, markReply]

def jsxAttributeNameReply (src : Input) (ctx : Context) (pos : Nat) (nested : Reply Node) :
    Reply Node :=
  if ctx.mode = .tsx then
    choiceReply (markReply .jsx_attribute_name "namespace" pos nested)
      (jsxAttributeIdentifierReply ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag))
  else .fail .miss

theorem run_jsx_attribute_name (d : Nat) :
    Read.run grammar src (d + 1) .jsx_attribute_name ctx pos =
      jsxAttributeNameReply src ctx pos (Read.run grammar src d .jsx_namespaced_name ctx pos) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxAttributeName = _
  rw [jsxAttributeName, Doc.eval_choice, Doc.eval_tag, Doc.eval_ref,
    nameLeaf, Doc.eval_tag, jsxAttributeNameReply]
  by_cases mode : ctx.mode = .tsx
  · rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
      ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
      Doc.eval_mapWithContext, Read.eval_jsxIdentifier (src := src), jsxAttributeIdentifierReply]
    cases jsxWordReply false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag) <;> rfl
  · simp [enabled, Rule.alts, group, mode, choiceReply]

end Spec.TypeScript.Full.Read
