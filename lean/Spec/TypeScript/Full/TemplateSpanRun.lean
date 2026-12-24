import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.TemplateEval

namespace Spec.TypeScript.Full

open Initial

def TemplateTarget.childLabel : TemplateTarget → String
  | .expression => "expression"
  | .type => "type"

def templateSpanEnd (src : Read.Input) (ctx : Context) (r : Rule) (target : TemplateTarget)
    (goal : Goal) (value : Node) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .templateMiddle then
      .hit (Node.templateSpan target ctx value (Node.inContext ctx t.span .templateMiddle templateFields))
        t.span.stop ⟨[t], [⟨r, "middle", pos, t.span.stop⟩]⟩
    else if t.kind = .templateTail then
      .hit (Node.templateSpan target ctx value (Node.inContext ctx t.span .templateTail templateFields))
        t.span.stop ⟨[t], [⟨r, "tail", pos, t.span.stop⟩]⟩
    else .fail (.syntaxError pos)

def templateSpanReply (src : Read.Input) (ctx : Context) (pos : Nat) (r : Rule)
    (target : TemplateTarget) (goal : Goal) (answer : Reply Node) : Reply Node :=
  match answer with
  | .fail why => .fail why
  | .hit value q first =>
    prependReply {first with marks := ⟨r, target.childLabel, pos, q⟩ :: first.marks}
      (templateSpanEnd src ctx r target goal value q)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
  {target : TemplateTarget} {goal : Goal} {extra : Rule → Bool} {v value : Node} {tr : Derivation}

theorem templateSpan_isTail (target : TemplateTarget) (ctx : Context) (value lit : Node) :
    (Node.templateSpan target ctx value lit).isTemplateTail = (lit.kind == .templateTail) := by
  cases target <;> rfl

theorem templateSpanEnd_committed :
    templateSpanEnd src ctx r target goal value pos ≠ .fail .miss := by
  unfold templateSpanEnd
  split
  · simp
  split
  · simp
  split <;> simp

theorem templateSpanEnd_settled (owner : Rule) :
    templateSpanEnd src ctx r target goal value pos ≠ .fail (.pending owner) := by
  unfold templateSpanEnd
  split
  · simp
  split
  · simp
  split <;> simp

theorem templateSpanEnd_progress
    (hit : templateSpanEnd src ctx r target goal value pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  unfold templateSpanEnd at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk =>
      cases hit
      exact Read.scan_progress (src := src) hs (by rw [hk]; decide)
    split at hit
    next hk =>
      cases hit
      exact Read.scan_progress (src := src) hs (by rw [hk]; decide)
    · contradiction

theorem eval_templateSpanForm {child middle tail : Alternative r}
    (hc : child.val = target.childLabel) (hm : middle.val = "middle") (ht : tail.val = "tail")
    (ac : enabled r child ctx = true) (am : enabled r middle ctx = true)
    (atEnd : enabled r tail ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (templateSpanForm target child middle tail goal) =
      templateSpanReply src ctx pos r target goal (Doc.eval (owner := r) src.entry src.bytes call ctx pos target.child) := by
  simp only [templateSpanForm]
  rw [Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left ac, hc, templateSpanReply.eq_def]
  cases Doc.eval (owner := r) src.entry src.bytes call ctx pos target.child with
  | fail => rfl
  | hit value q first =>
    simp only [markReply]
    rw [Doc.eval_cut, Doc.eval_choice]
    simp only [Leaf.form, Doc.eval_tag, ite_eq_left am, ite_eq_left atEnd, Doc.eval_mapWithContext]
    simp only [Doc.eval, hm, ht, templateSpanEnd]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q goal with
    | error => rfl
    | ok t =>
      by_cases mid : t.kind = .templateMiddle
      · simp [mid, markReply, choiceReply, cutReply, prependReply]
      by_cases last : t.kind = .templateTail
      · simp [last, markReply, choiceReply, cutReply, prependReply]
      · simp [mid, last, markReply, choiceReply, cutReply, prependReply]

theorem run_incremental_template_span (d : Nat) (on : extra .template_span = true) :
    Read.run (incremental extra) src (d + 1) .template_span ctx pos =
      templateSpanReply src ctx pos .template_span .expression .templateContinuation
        (Read.run (incremental extra) src d .expression (ctx.enter .allowIn) pos) := by
  rw [Read.incremental_step (body := templateSpan) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos templateSpan = _
  rw [templateSpan, eval_templateSpanForm (src := src)] <;> rfl

theorem run_incremental_tagged_template_span (d : Nat) (on : extra .tagged_template_span = true) :
    Read.run (incremental extra) src (d + 1) .tagged_template_span ctx pos =
      templateSpanReply src ctx pos .tagged_template_span .expression .taggedTemplateContinuation
        (Read.run (incremental extra) src d .expression (ctx.enter .allowIn) pos) := by
  rw [Read.incremental_step (body := taggedTemplateSpan) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos taggedTemplateSpan = _
  rw [taggedTemplateSpan, eval_templateSpanForm (src := src)] <;> rfl

theorem run_incremental_template_type_span (d : Nat) (on : extra .template_type_span = true) :
    Read.run (incremental extra) src (d + 1) .template_type_span ctx pos =
      templateSpanReply src ctx pos .template_type_span .type .templateContinuation
        (Read.run (incremental extra) src d .type ctx pos) := by
  rw [Read.incremental_step (body := templateTypeSpan) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos templateTypeSpan = _
  rw [templateTypeSpan, eval_templateSpanForm (src := src)] <;> rfl

end Spec.TypeScript.Full
