import Spec.TypeScript.Full.ExpressionEval
import Spec.TypeScript.Full.Traversal
import Spec.TypeScript.Through

namespace Spec.TypeScript.Full

open Initial

def Interpolation (target : TemplateTarget) (src : Source) (call : Call Value) (ctx : Context) (goal : Goal)
    (pos : Nat) (span : Node) (stop : Nat) (tr : Derivation) (terminal : Bool) : Prop :=
  ∃ expr : Node, ∃ q first t lit,
    (match target with
      | .expression => call .expression (ctx.enter .allowIn) pos = .hit expr q first
      | .type => call .type ctx pos = .hit expr q first) ∧
    scan src q goal ctx.mode = .ok t ∧ t.span.stop = stop ∧
    t.kind = (if terminal then .templateTail else .templateMiddle) ∧
    lit = (if terminal then Node.inContext ctx t.span .templateTail templateFields
      else Node.inContext ctx t.span .templateMiddle templateFields) ∧
    span = Node.templateSpan target ctx expr lit ∧ tr.tokens = first.tokens ++ [t]

inductive TemplateSpans (target : TemplateTarget) (src : Source) (call : Call Value) (ctx : Context)
    (goal : Goal) : Nat → List Node → Nat → Derivation → Prop where
  | tail {p x q first} :
      p < q → Interpolation target src call ctx goal p x q first true →
      TemplateSpans target src call ctx goal p [x] q first
  | middle {p x q first xs last rest} :
      p < q → Interpolation target src call ctx goal p x q first false →
      TemplateSpans target src call ctx goal q xs last rest →
      TemplateSpans target src call ctx goal p (x :: xs) last (first.append rest)

variable {target : TemplateTarget} {r : Rule} {src : Source} {call : Call Value} {ctx : Context} {goal : Goal}
  {pos stop : Nat} {tr : Derivation} {value : Node} {xs : List Node}

theorem templateSpan_children (target : TemplateTarget) (expr lit : Node) :
    (Node.templateSpan target ctx expr lit).children = [expr, lit] ∧
      (Node.templateSpan target ctx expr lit).span = ⟨expr.span.start, lit.span.stop⟩ := by
  cases target <;> exact ⟨rfl, rfl⟩

private theorem fragment_hit {leaf : Leaf r}
    (hit : eval src call ctx pos (leaf.form goal) = .hit value stop tr) :
    ∃ t, scan src pos goal ctx.mode = .ok t ∧ t.span.stop = stop ∧ t.kind = leaf.token ∧
      value = Node.inContext ctx t.span leaf.kind (leaf.fields t) ∧ tr.tokens = [t] := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨_, ht, rfl⟩ := eval_mapWithContext_hit.mp h
  rw [eval] at ht
  split at ht
  · contradiction
  next t hs =>
    split at ht
    next hk => cases ht; exact ⟨_, hs, rfl, hk.1, rfl, rfl⟩
    · contradiction

private theorem choice_hit {a b : Body r Node}
    (hit : eval src call ctx pos (.choice a b) = .hit value stop tr) :
    eval src call ctx pos a = .hit value stop tr ∨ eval src call ctx pos b = .hit value stop tr := by
  rw [eval] at hit
  split at hit
  · exact .inr hit
  · exact .inl hit

theorem templateSpanForm_hit {expr middle tail : Alternative r}
    (hit : eval src call ctx pos (templateSpanForm target expr middle tail goal) = .hit value stop tr) :
    Interpolation target src call ctx goal pos value stop tr value.isTemplateTail := by
  simp only [templateSpanForm] at hit
  obtain ⟨⟨e, lit⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, he, hl, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨_, first, hc, rfl⟩ := eval_tag_hit.mp he
  rcases choice_hit (eval_cut_hit.mp hl) with part | part
  all_goals
    obtain ⟨t, hs, hq, hk, rfl, ht⟩ := fragment_hit part
    cases target <;> exact ⟨e, q, first, t, _, hc, hs, hq, hk, rfl, rfl, by simp [Derivation.append, ht]⟩

theorem TemplateSpans.ofThrough {step : Nat → Reply Node}
    (steps : Through Node.isTemplateTail step pos xs stop tr)
    (pair : ∀ p x q t, step p = .hit x q t →
      Interpolation target src call ctx goal p x q t x.isTemplateTail) :
    TemplateSpans target src call ctx goal pos xs stop tr := by
  induction steps with
  | stop h hp hd => exact .tail hp (hd ▸ pair _ _ _ _ h)
  | next h hp hd _ ih => exact .middle hp (hd ▸ pair _ _ _ _ h) ih

theorem templateSpans_hit {d : Nat}
    (steps : Through Node.isTemplateTail (fun p =>
      eval (owner := .template_expression) src (run grammar src (d + 1)) ctx p
        (.cut (.ref .template_span))) pos xs stop tr) :
    TemplateSpans .expression src (run grammar src d) ctx .templateContinuation pos xs stop tr := by
  apply TemplateSpans.ofThrough steps
  intro p x q t h
  change eval (owner := .template_expression) _ _ _ _ (.cut (.ref .template_span)) = _ at h
  have hit := eval_cut_hit.mp h
  change eval src (run grammar src d) ctx p templateSpan = _ at hit
  exact templateSpanForm_hit hit

theorem substitutedTemplate_hit {label : Alternative r} {span : Body r Node}
    (hit : eval src call ctx pos (substitutedTemplate target label goal span) = .hit value stop tr) :
    ∃ head xs rest, scan src pos goal ctx.mode = .ok head ∧ head.kind = .templateHead ∧
      Through Node.isTemplateTail (fun p => eval src call ctx p (.cut span)) head.span.stop xs stop rest ∧
      value = Node.template target ctx head xs stop ∧ tr.tokens = head :: rest.tokens ∧
      tr.marks = ⟨r, label.val, pos, stop⟩ :: rest.marks := by
  obtain ⟨_, _, body, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨head, xs, last⟩, h, rfl⟩ := eval_mapWithContext_hit.mp body
  obtain ⟨_, _, _, first, after, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨_, rest, _, steps, final, rfl⟩ := eval_seq_hit.mp after
  rw [eval_here] at final
  cases final
  rw [eval] at first
  split at first
  · contradiction
  next t hs =>
    split at first
    next hk =>
      cases first
      refine ⟨head, xs, rest, hs, hk.1, (eval_through_hit.mp steps).2, rfl, ?_⟩
      simp [Derivation.append]
    · contradiction

theorem templateForm_substituted {lit label : Alternative r} {span : Body r Node}
    (hit : eval src call ctx pos (templateForm lit label goal span) = .hit value stop tr)
    (sub : value.kind = .templateExpression) :
    eval src call ctx pos (substitutedTemplate .expression label goal span) = .hit value stop tr := by
  rcases choice_hit hit with plain | body
  · obtain ⟨_, _, _, _, rfl, _⟩ := fragment_hit plain
    contradiction
  exact body

theorem templateExpression_hit {d : Nat}
    (hit : run grammar src (d + 2) .template_expression ctx pos = .hit value stop tr)
    (sub : value.kind = .templateExpression) :
    ∃ head spans rest, scan src pos .templateStart ctx.mode = .ok head ∧ head.kind = .templateHead ∧
      TemplateSpans .expression src (run grammar src d) ctx .templateContinuation
        head.span.stop spans stop rest ∧
      value = Node.template .expression ctx head spans stop ∧ tr.tokens = head :: rest.tokens ∧
      tr.marks = ⟨.template_expression, "substituted", pos, stop⟩ :: rest.marks := by
  change eval src (run grammar src (d + 1)) ctx pos templateExpression = _ at hit
  obtain ⟨head, spans, rest, hs, hk, through, h⟩ :=
    substitutedTemplate_hit (templateForm_substituted hit sub)
  exact ⟨head, spans, rest, hs, hk, templateSpans_hit through, h⟩

theorem taggedTemplate_hit {d : Nat}
    (hit : run grammar src (d + 2) .tagged_template ctx pos = .hit value stop tr)
    (sub : value.kind = .templateExpression) :
    ∃ head spans rest, scan src pos .normal ctx.mode = .ok head ∧ head.kind = .templateHead ∧
      TemplateSpans .expression src (run grammar src d) ctx .taggedTemplateContinuation
        head.span.stop spans stop rest ∧
      value = Node.template .expression ctx head spans stop ∧ tr.tokens = head :: rest.tokens ∧
      tr.marks = ⟨.tagged_template, "substituted", pos, stop⟩ :: rest.marks := by
  change eval src (run grammar src (d + 1)) ctx pos taggedTemplate = _ at hit
  obtain ⟨head, spans, rest, hs, hk, through, h⟩ :=
    substitutedTemplate_hit (templateForm_substituted hit sub)
  refine ⟨head, spans, rest, hs, hk, TemplateSpans.ofThrough through ?_, h⟩
  intro p x q t step
  have pair := eval_cut_hit.mp step
  change eval src (run grammar src d) ctx p taggedTemplateSpan = _ at pair
  exact templateSpanForm_hit pair

theorem templateLiteralType_hit {d : Nat}
    (hit : run grammar src (d + 2) .template_literal_type ctx pos = .hit value stop tr) :
    ∃ head spans rest, scan src pos .templateStart ctx.mode = .ok head ∧ head.kind = .templateHead ∧
      TemplateSpans .type src (run grammar src d) ctx .templateContinuation
        head.span.stop spans stop rest ∧
      value = Node.template .type ctx head spans stop ∧ tr.tokens = head :: rest.tokens ∧
      tr.marks = ⟨.template_literal_type, "substituted", pos, stop⟩ :: rest.marks := by
  change eval src (run grammar src (d + 1)) ctx pos templateLiteralType = _ at hit
  unfold templateLiteralType at hit
  obtain ⟨head, spans, rest, hs, hk, through, h⟩ := substitutedTemplate_hit hit
  refine ⟨head, spans, rest, hs, hk, TemplateSpans.ofThrough through ?_, h⟩
  intro p x q t step
  have pair := eval_cut_hit.mp step
  change eval src (run grammar src d) ctx p templateTypeSpan = _ at pair
  exact templateSpanForm_hit pair

end Spec.TypeScript.Full
