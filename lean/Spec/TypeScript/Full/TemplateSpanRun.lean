import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.TemplateEval

namespace Spec.TypeScript.Full

open Initial

def TemplateTarget.childLabel : TemplateTarget → String
  | .expression => "expression"
  | .type => "type"

def templateSpanEnd (src : Source) (ctx : Context) (r : Rule) (target : TemplateTarget)
    (goal : Goal) (value : Node) (pos : Nat) : Reply Node :=
  match scan src pos goal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .templateMiddle then
      .hit (Node.templateSpan target ctx value (Node.inContext ctx t.span .templateMiddle templateFields))
        t.span.stop ⟨[t], [⟨r, "middle", pos, t.span.stop⟩]⟩
    else if t.kind = .templateTail then
      .hit (Node.templateSpan target ctx value (Node.inContext ctx t.span .templateTail templateFields))
        t.span.stop ⟨[t], [⟨r, "tail", pos, t.span.stop⟩]⟩
    else .fail (.syntaxError pos)

def templateSpanReply (src : Source) (ctx : Context) (pos : Nat) (r : Rule)
    (target : TemplateTarget) (goal : Goal) (answer : Reply Node) : Reply Node :=
  match answer with
  | .fail why => .fail why
  | .hit value q first =>
    prependReply {first with marks := ⟨r, target.childLabel, pos, q⟩ :: first.marks}
      (templateSpanEnd src ctx r target goal value q)

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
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
    pos < stop ∧ stop ≤ src.length := by
  unfold templateSpanEnd at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk =>
      cases hit
      exact scan_progress hs (by rw [hk]; decide)
    split at hit
    next hk =>
      cases hit
      exact scan_progress hs (by rw [hk]; decide)
    · contradiction

theorem eval_templateSpanForm {child middle tail : Alternative r}
    (hc : child.val = target.childLabel) (hm : middle.val = "middle") (ht : tail.val = "tail")
    (ac : enabled r child ctx = true) (am : enabled r middle ctx = true)
    (atEnd : enabled r tail ctx = true) :
    eval src call ctx pos (templateSpanForm target child middle tail goal) =
      templateSpanReply src ctx pos r target goal (eval (owner := r) src call ctx pos target.child) := by
  simp only [templateSpanForm]
  rw [eval_mapWithContext, eval, eval_tag, ite_eq_left ac, hc, templateSpanReply.eq_def]
  cases eval (owner := r) src call ctx pos target.child with
  | fail => rfl
  | hit value q first =>
    simp only [markReply]
    rw [eval_cut, eval_choice]
    simp only [Leaf.form, eval_tag, ite_eq_left am, ite_eq_left atEnd, eval_mapWithContext]
    simp only [eval, hm, ht, templateSpanEnd]
    cases scan src q goal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases mid : t.kind = .templateMiddle
      · simp [mid, markReply, choiceReply, cutReply, prependReply]
      by_cases last : t.kind = .templateTail
      · simp [last, markReply, choiceReply, cutReply, prependReply]
      · simp [mid, last, markReply, choiceReply, cutReply, prependReply]

theorem run_incremental_template_span (d : Nat) (on : extra .template_span = true) :
    run (incremental extra) src (d + 1) .template_span ctx pos =
      templateSpanReply src ctx pos .template_span .expression .templateContinuation
        (run (incremental extra) src d .expression (ctx.enter .allowIn) pos) := by
  rw [run, incremental_step (body := templateSpan) on rfl]
  change eval src (run (incremental extra) src d) ctx pos templateSpan = _
  rw [templateSpan, eval_templateSpanForm] <;> rfl

theorem run_incremental_tagged_template_span (d : Nat) (on : extra .tagged_template_span = true) :
    run (incremental extra) src (d + 1) .tagged_template_span ctx pos =
      templateSpanReply src ctx pos .tagged_template_span .expression .taggedTemplateContinuation
        (run (incremental extra) src d .expression (ctx.enter .allowIn) pos) := by
  rw [run, incremental_step (body := taggedTemplateSpan) on rfl]
  change eval src (run (incremental extra) src d) ctx pos taggedTemplateSpan = _
  rw [taggedTemplateSpan, eval_templateSpanForm] <;> rfl

theorem run_incremental_template_type_span (d : Nat) (on : extra .template_type_span = true) :
    run (incremental extra) src (d + 1) .template_type_span ctx pos =
      templateSpanReply src ctx pos .template_type_span .type .templateContinuation
        (run (incremental extra) src d .type ctx pos) := by
  rw [run, incremental_step (body := templateTypeSpan) on rfl]
  change eval src (run (incremental extra) src d) ctx pos templateTypeSpan = _
  rw [templateTypeSpan, eval_templateSpanForm] <;> rfl

end Spec.TypeScript.Full
