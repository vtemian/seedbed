import Spec.TypeScript.Full.TemplateRestRun

namespace Spec.TypeScript.Full

open Initial

def TemplateTarget.allowsLiteral : TemplateTarget → Bool
  | .expression => true
  | .type => false

def templateReply (src : Source) (ctx : Context) (pos : Nat) (r : Rule)
    (target : TemplateTarget) (goal : Goal) (child : Nat → Reply Node) : Reply Node :=
  match scan src pos goal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if target.allowsLiteral = true ∧ t.kind = .noSubstitutionTemplateLiteral then
      .hit (Node.inContext ctx t.span .noSubstitutionTemplateLiteral templateFields)
        t.span.stop ⟨[t], [⟨r, "literal", pos, t.span.stop⟩]⟩
    else if t.kind = .templateHead then
      markReply r "substituted" pos (prependReply {tokens := [t]}
        (templateRest target ctx t (emptyArrayItems t.span.stop) child
          (src.length - t.span.stop + 1)))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}
  {target : TemplateTarget} {goal : Goal} {extra : Rule → Bool} {span : Body r Node}
  {label lit : Alternative r} {child : Nat → Reply Node} {head : Token}

theorem templateReply_head (scanHead : scan src pos goal ctx.mode = .ok head)
    (kind : head.kind = .templateHead) :
    templateReply src ctx pos r target goal child =
      markReply r "substituted" pos (prependReply {tokens := [head]}
        (templateRest target ctx head (emptyArrayItems head.span.stop) child
          (src.length - head.span.stop + 1))) := by
  simp [templateReply, scanHead, kind]

theorem eval_substitutedTemplate (name : label.val = "substituted")
    (active : enabled r label ctx = true) :
    eval src call ctx pos (substitutedTemplate target label goal span) =
      match scan src pos goal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .templateHead then
          markReply r "substituted" pos (prependReply {tokens := [t]}
            (templateRest target ctx t (emptyArrayItems t.span.stop)
              (fun p => eval src call ctx p span) (src.length - t.span.stop + 1)))
        else .fail .miss := by
  rw [substitutedTemplate, eval_tag, ite_eq_left active, name, eval_mapWithContext, eval, eval]
  cases scan src pos goal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .templateHead
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval]
      simp only [eval_cut, eval_here, templateRest, emptyArrayItems]
      cases gatherThrough Node.isTemplateTail (fun p => cutReply p (eval src call ctx p span))
          t.span.stop (src.length - t.span.stop + 1) with
      | fail => rfl
      | hit => simp [markReply, prependReply, Derivation.append]
    · simp [hk, markReply]

theorem eval_templateForm (literalName : lit.val = "literal") (name : label.val = "substituted")
    (activeLit : enabled r lit ctx = true) (active : enabled r label ctx = true) :
    eval src call ctx pos (templateForm lit label goal span) =
      templateReply src ctx pos r .expression goal (fun p => eval src call ctx p span) := by
  simp only [templateForm]
  rw [eval_choice, eval_substitutedTemplate name active, Leaf.form, eval_tag,
    ite_eq_left activeLit, literalName, eval_mapWithContext, eval, templateReply]
  cases scan src pos goal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .noSubstitutionTemplateLiteral <;>
      simp [hk, TemplateTarget.allowsLiteral, markReply, choiceReply]

theorem eval_templateLiteralType :
    eval src call ctx pos templateLiteralType =
      templateReply src ctx pos .template_literal_type .type .templateStart
        (call .template_type_span ctx) := by
  rw [templateLiteralType, eval_substitutedTemplate]
  · simp [templateReply, TemplateTarget.allowsLiteral, eval_ref]
  · rfl
  · rfl

theorem run_incremental_template_expression (d : Nat) (on : extra .template_expression = true) :
    run (incremental extra) src (d + 1) .template_expression ctx pos =
      templateReply src ctx pos .template_expression .expression .templateStart
        (run (incremental extra) src d .template_span ctx) := by
  rw [run, incremental_step (body := templateExpression) on rfl]
  change eval src (run (incremental extra) src d) ctx pos templateExpression = _
  rw [templateExpression, eval_templateForm] <;> rfl

theorem run_incremental_tagged_template (d : Nat) (on : extra .tagged_template = true) :
    run (incremental extra) src (d + 1) .tagged_template ctx pos =
      templateReply src ctx pos .tagged_template .expression .normal
        (run (incremental extra) src d .tagged_template_span ctx) := by
  rw [run, incremental_step (body := taggedTemplate) on rfl]
  change eval src (run (incremental extra) src d) ctx pos taggedTemplate = _
  rw [taggedTemplate, eval_templateForm] <;> rfl

theorem run_incremental_template_literal_type (d : Nat) (on : extra .template_literal_type = true) :
    run (incremental extra) src (d + 1) .template_literal_type ctx pos =
      templateReply src ctx pos .template_literal_type .type .templateStart
        (run (incremental extra) src d .template_type_span ctx) := by
  rw [run, incremental_step (body := templateLiteralType) on rfl]
  exact eval_templateLiteralType (call := run (incremental extra) src d)

end Spec.TypeScript.Full
