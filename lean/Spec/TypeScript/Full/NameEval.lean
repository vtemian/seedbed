import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def nameReply (r : Rule) (ctx : Context) (pos : Nat) (accepts : TokenKind → Bool) :
    ScanResult → Reply Node
  | .error d => .fail (.lexical d)
  | .ok t =>
    if accepts t.kind then
      .hit (Node.inContext ctx t.span .identifier (.derived .nil)) t.span.stop
        ⟨[t], [⟨r, "name", pos, t.span.stop⟩]⟩
    else .fail .miss

variable {src : Source} {ctx : Context} {pos : Nat} {r : Rule}

private theorem eval_plain (call : Call Value) (label : Alternative r) (role : NameRole)
    (he : enabled r label ctx = true) (hl : label.val = "name") :
    eval src call ctx pos (nameLeaf label (.name .normal role)) =
      nameReply r ctx pos role.accepts (scan src pos .normal ctx.mode) := by
  rw [nameLeaf, eval, ite_eq_left he, eval_mapWithContext, eval, hl]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : role.accepts t.kind = true
    · simp [nameReply, h, NameRole.accepts_ne_eof h, jsxEscape]
    · simp [nameReply, h]

private theorem eval_reference (call : Call Value) (label : Alternative r)
    (he : enabled r label ctx = true) (hl : label.val = "name") :
    eval src call ctx pos (nameLeaf label referenceToken) =
      nameReply r ctx pos (fun k => NameRole.ordinary.accepts k && ctx.permitsReference k)
        (scan src pos .normal ctx.mode) := by
  rw [nameLeaf, eval, ite_eq_left he, eval_mapWithContext, referenceToken, eval, eval, hl]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : NameRole.ordinary.accepts t.kind = true
    · cases hp : ctx.permitsReference t.kind <;>
        simp [nameReply, h, NameRole.accepts_ne_eof h, jsxEscape, hp]
    · simp [nameReply, h]

theorem run_identifier_reference (d : Nat) :
    run grammar src (d + 1) .identifier_reference ctx pos =
      nameReply .identifier_reference ctx pos (fun k => NameRole.ordinary.accepts k && ctx.permitsReference k)
        (scan src pos .normal ctx.mode) :=
  eval_reference (run grammar src d) ⟨"name", by decide⟩ rfl rfl

theorem run_label_identifier (d : Nat) :
    run grammar src (d + 1) .label_identifier ctx pos =
      nameReply .label_identifier ctx pos (fun k => NameRole.ordinary.accepts k && ctx.permitsReference k)
        (scan src pos .normal ctx.mode) :=
  eval_reference (run grammar src d) ⟨"name", by decide⟩ rfl rfl

theorem run_binding_identifier (d : Nat) :
    run grammar src (d + 1) .binding_identifier ctx pos =
      nameReply .binding_identifier ctx pos NameRole.ordinary.accepts (scan src pos .normal ctx.mode) :=
  eval_plain (run grammar src d) ⟨"name", by decide⟩ .ordinary rfl rfl

theorem run_property_identifier (d : Nat) :
    run grammar src (d + 1) .property_identifier ctx pos =
      nameReply .property_identifier ctx pos NameRole.property.accepts (scan src pos .normal ctx.mode) :=
  eval_plain (run grammar src d) ⟨"name", by decide⟩ .property rfl rfl

end Spec.TypeScript.Full
