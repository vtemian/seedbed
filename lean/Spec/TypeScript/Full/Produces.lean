import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

def Produces {r : Rule} {α : Type} (a : Body r α) (P : α → Prop) : Prop :=
  ∀ ⦃src d ctx pos stop tr value⦄,
    eval src (run grammar src d) ctx pos a = .hit value stop tr → P value

def NonElision (n : Node) : Prop := n.kind ≠ .omittedExpression

namespace Produces

variable {r k : Rule} {α β : Type} {a b : Body r α} {c : Body r β}
  {P : α → Prop} {Q : β → Prop}

theorem choice (left : Produces a P) (right : Produces b P) :
    Produces (.choice a b) P := by
  intro src d ctx pos stop tr value hit
  rw [eval] at hit
  split at hit
  · exact right hit
  · exact left hit

theorem tag {label : Alternative r} (inner : Produces a P) :
    Produces (.tag label a) P := by
  intro src d ctx pos stop tr value hit
  obtain ⟨_, _, h, _⟩ := eval_tag_hit.mp hit
  exact inner h

theorem build {f : Context → α → β} (create : ∀ ctx x, Q (f ctx x)) :
    Produces (.mapWithContext f a) Q := by
  intro src d ctx pos stop tr value hit
  obtain ⟨x, _, rfl⟩ := eval_mapWithContext_hit.mp hit
  exact create ctx x

theorem fst (left : Produces a P) : Produces (.map Prod.fst (.seq a c)) P := by
  intro src d ctx pos stop tr value hit
  obtain ⟨⟨x, y⟩, h, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, first, _, _⟩ := eval_seq_hit.mp h
  exact left first

theorem snd (right : Produces c Q) : Produces (.map Prod.snd (.seq a c)) Q := by
  intro src d ctx pos stop tr value hit
  obtain ⟨⟨x, y⟩, h, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, _, second, _⟩ := eval_seq_hit.mp h
  exact right second

theorem within {scope : Scope} (inner : Produces a P) :
    Produces (.within scope a) P := by
  intro src d ctx pos stop tr value hit
  rw [eval_within] at hit
  exact inner hit

theorem cut (inner : Produces a P) : Produces (.cut a) P := by
  intro src d ctx pos stop tr value hit
  exact inner (eval_cut_hit.mp hit)

theorem runHit (form : Body k (Value k)) {R : Value k → Prop}
    (body : ∀ src d ctx pos, run grammar src (d + 1) k ctx pos =
      eval src (run grammar src d) ctx pos form)
    (inner : Produces form R) {src d ctx pos stop tr value}
    (hit : run grammar src d k ctx pos = .hit value stop tr) : R value := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [body] at hit
    exact inner hit

theorem ofRule (form : Body k (Value k)) {R : Value k → Prop}
    (body : ∀ src d ctx pos, run grammar src (d + 1) k ctx pos =
      eval src (run grammar src d) ctx pos form)
    (inner : Produces form R) : Produces (r := r) (.ref k) R := by
  intro src d ctx pos stop tr value hit
  rw [eval_ref] at hit
  exact runHit form body inner hit

theorem fold {src d ctx pos stop tr xs} (combine : β → α → β)
    (step : Produces a (fun x => ∀ y, Q (combine y x)))
    (hit : eval src (run grammar src d) ctx pos (.many a) = .hit xs stop tr)
    (base : β) (start : Q base) : Q (xs.foldl combine base) := by
  have repeated := (eval_many_hit.mp hit).2
  clear hit
  induction repeated generalizing base with
  | stop => exact start
  | next first _ _ ih => exact ih _ (step first base)

theorem foldLeft {combine : β → α → β} (head : Produces c Q)
    (tail : Produces a (fun x => ∀ y, Q (combine y x))) :
    Produces (.foldLeft combine c a) Q := by
  intro src d ctx pos stop tr value hit
  obtain ⟨⟨base, xs⟩, pair, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, first, rest, _⟩ := eval_seq_hit.mp pair
  exact fold (Q := Q) combine tail rest base (head first)

end Produces
end Spec.TypeScript.Full
