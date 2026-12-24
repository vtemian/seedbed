import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TemplateRestRun

namespace Spec.TypeScript.Full

open Initial

def TemplateTarget.allowsLiteral : TemplateTarget → Bool
  | .expression => true
  | .type => false

def templateReply (src : Read.Input) (ctx : Context) (pos : Nat) (r : Rule)
    (target : TemplateTarget) (goal : Goal) (child : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if target.allowsLiteral = true ∧ t.kind = .noSubstitutionTemplateLiteral then
      .hit (Node.inContext ctx t.span .noSubstitutionTemplateLiteral templateFields)
        t.span.stop ⟨[t], [⟨r, "literal", pos, t.span.stop⟩]⟩
    else if t.kind = .templateHead then
      markReply r "substituted" pos (prependReply {tokens := [t]}
        (templateRest target ctx t (emptyArrayItems t.span.stop) child
          (src.bytes.length - t.span.stop + 1)))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}
  {target : TemplateTarget} {goal : Goal} {extra : Rule → Bool} {span : Body r Node}
  {label lit : Alternative r} {child : Nat → Reply Node} {head : Token}

theorem templateReply_head (scanHead : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal = .ok head)
    (kind : head.kind = .templateHead) :
    templateReply src ctx pos r target goal child =
      markReply r "substituted" pos (prependReply {tokens := [head]}
        (templateRest target ctx head (emptyArrayItems head.span.stop) child
          (src.bytes.length - head.span.stop + 1))) := by
  simp [templateReply, scanHead, kind]

theorem eval_substitutedTemplate (name : label.val = "substituted")
    (active : enabled r label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (substitutedTemplate target label goal span) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .templateHead then
          markReply r "substituted" pos (prependReply {tokens := [t]}
            (templateRest target ctx t (emptyArrayItems t.span.stop)
              (fun p => Doc.eval src.entry src.bytes call ctx p span) (src.bytes.length - t.span.stop + 1)))
        else .fail .miss := by
  rw [substitutedTemplate, Doc.eval_tag, ite_eq_left active, name, Doc.eval_mapWithContext, Doc.eval, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .templateHead
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval]
      simp only [Doc.eval_cut, Doc.eval_here, templateRest, emptyArrayItems]
      cases gatherThrough Node.isTemplateTail (fun p => cutReply p (Doc.eval src.entry src.bytes call ctx p span))
          t.span.stop (src.bytes.length - t.span.stop + 1) with
      | fail => rfl
      | hit => simp [markReply, prependReply, Derivation.append]
    · simp [hk, markReply]

theorem eval_templateForm (literalName : lit.val = "literal") (name : label.val = "substituted")
    (activeLit : enabled r lit ctx = true) (active : enabled r label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (templateForm lit label goal span) =
      templateReply src ctx pos r .expression goal (fun p => Doc.eval src.entry src.bytes call ctx p span) := by
  simp only [templateForm]
  rw [Doc.eval_choice, eval_substitutedTemplate (src := src) name active, Leaf.form, Doc.eval_tag,
    ite_eq_left activeLit, literalName, Doc.eval_mapWithContext, Doc.eval, templateReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .noSubstitutionTemplateLiteral <;>
      simp [hk, TemplateTarget.allowsLiteral, markReply, choiceReply]

theorem eval_templateLiteralType :
    Doc.eval src.entry src.bytes call ctx pos templateLiteralType =
      templateReply src ctx pos .template_literal_type .type .templateStart
        (call .template_type_span ctx) := by
  rw [templateLiteralType, eval_substitutedTemplate (src := src)]
  · simp [templateReply, TemplateTarget.allowsLiteral, Doc.eval_ref]
  · rfl
  · rfl

theorem run_incremental_template_expression (d : Nat) (on : extra .template_expression = true) :
    Read.run (incremental extra) src (d + 1) .template_expression ctx pos =
      templateReply src ctx pos .template_expression .expression .templateStart
        (Read.run (incremental extra) src d .template_span ctx) := by
  rw [Read.incremental_step (body := templateExpression) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos templateExpression = _
  rw [templateExpression, eval_templateForm (src := src)] <;> rfl

theorem run_incremental_tagged_template (d : Nat) (on : extra .tagged_template = true) :
    Read.run (incremental extra) src (d + 1) .tagged_template ctx pos =
      templateReply src ctx pos .tagged_template .expression .normal
        (Read.run (incremental extra) src d .tagged_template_span ctx) := by
  rw [Read.incremental_step (body := taggedTemplate) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos taggedTemplate = _
  rw [taggedTemplate, eval_templateForm (src := src)] <;> rfl

theorem run_incremental_template_literal_type (d : Nat) (on : extra .template_literal_type = true) :
    Read.run (incremental extra) src (d + 1) .template_literal_type ctx pos =
      templateReply src ctx pos .template_literal_type .type .templateStart
        (Read.run (incremental extra) src d .template_type_span ctx) := by
  rw [Read.incremental_step (body := templateLiteralType) on rfl (by decide), Read.eval]
  exact eval_templateLiteralType (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
