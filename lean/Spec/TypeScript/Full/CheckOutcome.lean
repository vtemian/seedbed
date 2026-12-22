import Spec.TypeScript.Full.Checked

namespace Spec.TypeScript.Full

def CheckEnv.originAt (env : CheckEnv) (n : Node) (e : CheckEnv) : Prop :=
  (e = env ∧ (n.kind ≠ .regularExpressionLiteral ∨ Regex.diagnostics env.src n.span = [])) ∨
  (n.kind = .regularExpressionLiteral ∧ ∃ x ∈ Regex.diagnostics env.src n.span,
    e = {env with regexIssue := some x} ∧
      n.span.start < x.2.start ∧ x.2.start ≤ x.2.stop ∧ x.2.stop ≤ n.span.stop)

theorem CheckEnv.atNode_origin {env e : CheckEnv} {n : Node} (h : e ∈ env.atNode n) :
    env.originAt n e := by
  unfold atNode at h
  split at h
  next hk =>
    cases hd : Regex.diagnostics env.src n.span with
    | nil =>
      rw [hd] at h
      exact .inl ⟨List.mem_singleton.mp h, .inr hd⟩
    | cons x xs =>
      rw [hd] at h
      have hm : e ∈ (x :: xs).map (fun i => {env with regexIssue := some i}) := h
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
      rw [← hd] at hi
      exact .inr ⟨beq_iff_eq.mp hk, i, hi, he.symm, Regex.diagnostics_bounds hi⟩
  next hk => exact .inl ⟨List.mem_singleton.mp h, .inl fun eq => hk (beq_iff_eq.mpr eq)⟩

private theorem indexedCheck {checks : List SyntaxCheck} {env : CheckEnv} {v : Visit}
    {i : SyntaxIssue} {p : SyntaxCheck × Nat}
    (hp : p ∈ checks.zipIdx) (hit : SyntaxCheck.issue env v p = some i) :
    ∃ c : SyntaxCheck, (c, i.priority) ∈ checks.zipIdx ∧ c.run env v = some i.span ∧
      i = ⟨c.rule, c.alternative, i.span, i.priority⟩ := by
  unfold SyntaxCheck.issue at hit
  cases hs : p.1.run env v with
  | none => rw [hs] at hit; contradiction
  | some s =>
    rw [hs] at hit
    cases hit
    exact ⟨p.1, hp, hs, rfl⟩

theorem parseChecked_outcome {src : Source} {kind : FileKind} {i : SyntaxIssue}
    (hit : parseChecked src kind = .error (.inr i)) :
    ∃ f : SourceFile src kind, parseFile src kind = .ok f ∧
      (∃ before after, candidates syntaxChecks f.env f.tree = before ++ i :: after ∧
        (∀ x ∈ before, ¬ x.noLater i) ∧
        (∀ x ∈ candidates syntaxChecks f.env f.tree, i.noLater x)) ∧
      ∃ v ∈ f.tree.visits [],
        (v.node = f.tree ∨ (∃ item ∈ f.selected.items, v.node ∈ item.node.preorder) ∨
          v.node = f.eof) ∧
        ∃ e ∈ f.env.atNode v.node, f.env.originAt v.node e ∧
          ∃ c : SyntaxCheck, (c, i.priority) ∈ syntaxChecks.zipIdx ∧ c.run e v = some i.span ∧
            i = ⟨c.rule, c.alternative, i.span, i.priority⟩ := by
  obtain ⟨f, parsed, issue⟩ := parseChecked_issue.mp hit
  change firstIssue (candidates syntaxChecks f.env f.tree) = some i at issue
  obtain ⟨before, after, shape, earlier, least⟩ := firstIssue_stable issue
  have hm : i ∈ candidates syntaxChecks f.env f.tree := by rw [shape]; simp
  obtain ⟨v, hv, e, he, p, hp, run⟩ := candidates_mem.mp hm
  refine ⟨f, parsed, ⟨before, after, shape, earlier, least⟩, v, hv, ?_, e, he,
    CheckEnv.atNode_origin he, indexedCheck hp run⟩
  apply (f.reachable v.node).mp
  rw [← Node.visits_map [] f.tree]
  exact List.mem_map.mpr ⟨v, hv, rfl⟩

end Spec.TypeScript.Full
