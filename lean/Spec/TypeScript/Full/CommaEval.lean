import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

inductive CommaItems (src : Source) (d : Nat) (ctx : Context) :
    Nat → List (Token × Node) → Nat → Prop where
  | stop {p t} : scan src p .normal ctx.mode = .ok t → t.kind ≠ .comma →
      CommaItems src d ctx p [] p
  | next {p t right q first xs last} :
      scan src p .normal ctx.mode = .ok t → t.kind = .comma →
      run grammar src d .assignment_expression ctx t.span.stop = .hit right q first →
      p < q → CommaItems src d ctx q xs last → CommaItems src d ctx p ((t, right) :: xs) last

private def commaTail : Body .expression (Node → Node) :=
  .tag ⟨"comma", by decide⟩ (.mapWithContext (fun ctx (t, right) left =>
    Node.binary ctx left .comma t.span right)
    (.seq (tok .comma) (.cut (.ref .assignment_expression))))

variable {src : Source} {ctx : Context} {pos stop d : Nat} {tr : Derivation}

theorem CommaItems.last_miss {items} (steps : CommaItems src d ctx pos items stop) :
    ∃ t, scan src stop .normal ctx.mode = .ok t ∧ t.kind ≠ .comma := by
  induction steps with
  | stop hs hk => exact ⟨_, hs, hk⟩
  | next _ _ _ _ _ ih => exact ih

private theorem comma_miss (miss :
    eval src (run grammar src d) ctx pos commaTail = .fail .miss) :
    CommaItems src d ctx pos [] pos := by
  rw [commaTail, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval] at miss
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [hs, markReply] at miss
  | ok t =>
    refine .stop hs ?_
    intro hk
    simp only [hs, hk, eval_cut, eval_ref] at miss
    cases hr : run grammar src d .assignment_expression ctx t.span.stop with
    | fail reason => cases reason <;> simp [hr, cutReply, markReply] at miss
    | hit => simp [hr, cutReply, markReply] at miss

private theorem comma_fold {xs : List (Node → Node)}
    (steps : Repeated (fun p => eval src (run grammar src d) ctx p commaTail) pos xs stop tr) :
    ∃ items, CommaItems src d ctx pos items stop ∧ ∀ base,
      xs.foldl (fun left build => build left) base =
        items.foldl (fun left pair => Node.binary ctx left .comma pair.1.span pair.2) base := by
  induction steps with
  | stop miss => exact ⟨[], comma_miss miss, fun _ => rfl⟩
  | @next p build q first xs last rest step lt _ ih =>
    obtain ⟨items, tail, fold⟩ := ih
    obtain ⟨_, _, hm, _⟩ := eval_tag_hit.mp step
    obtain ⟨⟨t, right⟩, hs, rfl⟩ := eval_mapWithContext_hit.mp hm
    obtain ⟨mid, _, rhs, ht, hr, _⟩ := eval_seq_hit.mp hs
    rw [tok, eval] at ht
    split at ht
    · contradiction
    next token scanHit =>
      split at ht
      next hk =>
        cases ht
        exact ⟨_, .next scanHit hk.1 (eval_cut_hit.mp hr) lt tail, fun _ => fold _⟩
      · contradiction

theorem expression_hit {value : Node}
    (hit : run grammar src (d + 1) .expression ctx pos = .hit value stop tr) :
    ∃ head q first items,
      run grammar src d .assignment_expression (ctx.enter .expression) pos = .hit head q first ∧
      CommaItems src d (ctx.enter .expression) q items stop ∧
      value = items.foldl (fun left pair =>
        Node.binary (ctx.enter .expression) left .comma pair.1.span pair.2) head := by
  change eval src (run grammar src d) (ctx.enter .expression) pos
    (.foldLeft (fun left build => build left)
      (.tag ⟨"assignment", by decide⟩ (.ref .assignment_expression)) commaTail) = _ at hit
  obtain ⟨head, _, q, _, _, hh, _, steps, rfl, _⟩ := eval_foldLeft_hit.mp hit
  obtain ⟨_, first, ha, _⟩ := eval_tag_hit.mp hh
  obtain ⟨items, chain, fold⟩ := comma_fold steps
  exact ⟨head, q, first, items, ha, chain, fold head⟩

end Spec.TypeScript.Full
