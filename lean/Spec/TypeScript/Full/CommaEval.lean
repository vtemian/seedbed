import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

inductive CommaItems (src : Read.Input) (d : Nat) (ctx : Context) :
    Nat → List (Token × Node) → Nat → Prop where
  | stop {p t} : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok t → t.kind ≠ .comma →
      CommaItems src d ctx p [] p
  | next {p t right q first xs last} :
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok t → t.kind = .comma →
      Read.run grammar src d .assignment_expression ctx t.span.stop = .hit right q first →
      p < q → CommaItems src d ctx q xs last → CommaItems src d ctx p ((t, right) :: xs) last

private def commaTail : Body .expression (Node → Node) :=
  .tag ⟨"comma", by decide⟩ (.mapWithContext (fun ctx (t, right) left =>
    Node.binary ctx left .comma t.span right)
    (.seq (tok .comma) (.cut (.ref .assignment_expression))))

variable {src : Read.Input} {ctx : Context} {pos stop d : Nat} {tr : Derivation}

theorem CommaItems.last_miss {items} (steps : CommaItems src d ctx pos items stop) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok t ∧ t.kind ≠ .comma := by
  induction steps with
  | stop hs hk => exact ⟨_, hs, hk⟩
  | next _ _ _ _ _ ih => exact ih

private theorem comma_miss (miss :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos commaTail = .fail .miss) :
    CommaItems src d ctx pos [] pos := by
  rw [commaTail, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval] at miss
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [hs, markReply] at miss
  | ok t =>
    refine .stop hs ?_
    intro hk
    simp only [hs, hk, Doc.eval_cut, Doc.eval_ref] at miss
    cases hr : Read.run grammar src d .assignment_expression ctx t.span.stop with
    | fail reason => cases reason <;> simp [hr, cutReply, markReply] at miss
    | hit => simp [hr, cutReply, markReply] at miss

private theorem comma_fold {xs : List (Node → Node)}
    (steps : Repeated (fun p => Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p commaTail) pos xs stop tr) :
    ∃ items, CommaItems src d ctx pos items stop ∧ ∀ base,
      xs.foldl (fun left build => build left) base =
        items.foldl (fun left pair => Node.binary ctx left .comma pair.1.span pair.2) base := by
  induction steps with
  | stop miss => exact ⟨[], comma_miss miss, fun _ => rfl⟩
  | @next p build q first xs last rest step lt _ ih =>
    obtain ⟨items, tail, fold⟩ := ih
    obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp step
    obtain ⟨⟨t, right⟩, hs, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
    obtain ⟨mid, _, rhs, ht, hr, _⟩ := Doc.eval_seq_hit.mp hs
    rw [tok, Doc.eval] at ht
    split at ht
    · contradiction
    next token scanHit =>
      split at ht
      next hk =>
        cases ht
        exact ⟨_, .next scanHit hk.1 (Doc.eval_cut_hit.mp hr) lt tail, fun _ => fold _⟩
      · contradiction

theorem expression_hit {value : Node}
    (hit : Read.run grammar src (d + 1) .expression ctx pos = .hit value stop tr) :
    ∃ head q first items,
      Read.run grammar src d .assignment_expression (ctx.enter .expression) pos = .hit head q first ∧
      CommaItems src d (ctx.enter .expression) q items stop ∧
      value = items.foldl (fun left pair =>
        Node.binary (ctx.enter .expression) left .comma pair.1.span pair.2) head := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) (ctx.enter .expression) pos
    (.foldLeft (fun left build => build left)
      (.tag ⟨"assignment", by decide⟩ (.ref .assignment_expression)) commaTail) = _ at hit
  obtain ⟨head, _, q, _, _, hh, _, steps, rfl, _⟩ := Doc.eval_foldLeft_hit.mp hit
  obtain ⟨_, first, ha, _⟩ := Doc.eval_tag_hit.mp hh
  obtain ⟨items, chain, fold⟩ := comma_fold steps
  exact ⟨head, q, first, items, ha, chain, fold head⟩

end Spec.TypeScript.Full
