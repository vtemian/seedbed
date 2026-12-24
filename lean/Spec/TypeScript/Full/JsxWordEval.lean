import Spec.TypeScript.Full.JsxNameEval
import Spec.TypeScript.Combinators

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

def jsxWordReply (required : Bool) : ScanResult → Reply Token
  | .error e => .fail (.lexical e)
  | .ok t =>
    if NameRole.property.accepts t.kind then
      if t.flags.fixed || t.flags.braced then .fail (.syntaxError t.span.start)
      else .hit t t.span.stop { tokens := [t] }
    else if required then .fail (.syntaxError t.span.start) else .fail .miss

theorem jsxWordReply_hit {required : Bool} {item : ScanResult} {t : Token}
    {stop : Nat} {tr : Derivation} (h : jsxWordReply required item = .hit t stop tr) :
    item = .ok t ∧ stop = t.span.stop ∧ tr = { tokens := [t] } := by
  cases item with
  | error => cases h
  | ok x =>
    rw [jsxWordReply] at h
    split at h <;> split at h <;> cases h
    exact ⟨rfl, rfl, rfl⟩

theorem eval_jsxIdentifier {r : Rule} :
    eval (owner := r) src call ctx pos jsxIdentifier =
      jsxWordReply false (scan src pos .jsxTag ctx.mode) := by
  rw [jsxIdentifier, eval]
  cases scan src pos .jsxTag ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : NameRole.property.accepts t.kind = true
    · simp [jsxWordReply, jsxEscape, h, NameRole.accepts_ne_eof h]
    · simp [jsxWordReply, h]

def jsxNamespaceHit (ctx : Context) (pos : Nat) (ns colon name : Token) : Reply Node :=
  .hit (Node.inContext ctx ⟨ns.span.start, name.span.stop⟩ .jsxNamespacedName
    (.child (.jsxIdentifier ctx ns) (.child (.jsxIdentifier ctx name) .nil))) name.span.stop
    ⟨[ns, colon, name], [⟨.jsx_namespaced_name, "colon", pos, name.span.stop⟩]⟩

def jsxNamespacedNameReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    match jsxWordReply false (scan src pos .jsxTag ctx.mode) with
    | .fail reason => .fail reason
    | .hit ns _ _ =>
      match scan src ns.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok colon =>
        if colon.kind = .colon then
          match jsxWordReply true (scan src colon.span.stop .jsxTag ctx.mode) with
          | .fail reason => .fail reason
          | .hit name _ _ => jsxNamespaceHit ctx pos ns colon name
        else .fail .miss
  else .fail .miss

theorem run_jsx_namespaced_name (d : Nat) :
    run grammar src (d + 1) .jsx_namespaced_name ctx pos =
      jsxNamespacedNameReply src ctx pos := by
  change eval src (run grammar src d) ctx pos jsxNamespacedName = _
  rw [jsxNamespacedName, eval_tag, jsxNamespacedNameReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
    eval_mapWithContext, eval, eval_jsxIdentifier]
  cases hs : jsxWordReply false (scan src pos .jsxTag ctx.mode) with
  | fail => rfl
  | hit ns q first =>
    obtain ⟨_, rfl, rfl⟩ := jsxWordReply_hit hs
    dsimp only
    rw [eval, tok, eval]
    cases scan src ns.span.stop .normal ctx.mode with
    | error => rfl
    | ok colon =>
      by_cases hc : colon.kind = .colon
      · have hn : colon.kind ≠ .eof := by rw [hc]; decide
        simp only [ite_eq_left (And.intro hc hn), ite_eq_left hc, jsxIdentifier, eval]
        cases hn' : scan src colon.span.stop .jsxTag ctx.mode with
        | error => rfl
        | ok name =>
          by_cases h : NameRole.property.accepts name.kind = true
          · simp only [hn', jsxWordReply, ite_eq_left h,
              ite_eq_left (And.intro h (NameRole.accepts_ne_eof h)), jsxEscape,
              show (Goal.jsxTag == .jsxTag) = true by rfl, Bool.true_and]
            cases (name.flags.fixed || name.flags.braced) <;> rfl
          · simp [jsxWordReply, h, markReply]
      · simp [hc, markReply]

def jsxAttributeIdentifierReply (ctx : Context) (pos : Nat) (item : ScanResult) : Reply Node :=
  match jsxWordReply false item with
  | .fail reason => .fail reason
  | .hit name stop tr => .hit (.jsxIdentifier ctx name) stop
    { tr with marks := ⟨.jsx_attribute_name, "identifier", pos, stop⟩ :: tr.marks }

def jsxAttributeNameReply (src : Source) (ctx : Context) (pos : Nat) (nested : Reply Node) :
    Reply Node :=
  if ctx.mode = .tsx then
    choiceReply (markReply .jsx_attribute_name "namespace" pos nested)
      (jsxAttributeIdentifierReply ctx pos (scan src pos .jsxTag ctx.mode))
  else .fail .miss

theorem run_jsx_attribute_name (d : Nat) :
    run grammar src (d + 1) .jsx_attribute_name ctx pos =
      jsxAttributeNameReply src ctx pos (run grammar src d .jsx_namespaced_name ctx pos) := by
  change eval src (run grammar src d) ctx pos jsxAttributeName = _
  rw [jsxAttributeName, eval_choice, eval_tag, eval_ref, nameLeaf, eval_tag, jsxAttributeNameReply]
  by_cases mode : ctx.mode = .tsx
  · rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
      ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
      eval_mapWithContext, eval_jsxIdentifier, jsxAttributeIdentifierReply]
    cases jsxWordReply false (scan src pos .jsxTag ctx.mode) <;> rfl
  · simp [enabled, Rule.alts, group, mode, choiceReply]

end Spec.TypeScript.Full
