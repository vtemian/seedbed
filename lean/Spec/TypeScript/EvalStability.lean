import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

namespace Failure

inductive Propagates : Failure → Prop where
  | exhausted : Propagates .exhausted
  | pending (r : Rule) : Propagates (.pending r)
  | noProgress : Propagates .noProgress

end Failure

def StableExcept (allow : Failure → Prop) {α : Type} (x y : Reply α) : Prop :=
  (∃ e : Failure, e.Propagates ∧ allow e ∧ x = .fail e) ∨ x = y

variable {allow : Failure → Prop}

theorem gather_stableExcept {α : Type} {step step' : Nat → Reply α} (h : ∀ p, StableExcept allow (step p) (step' p))
    (pos fuel : Nat) : StableExcept allow (gather step pos fuel) (gather step' pos fuel) := by
  induction fuel generalizing pos with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [gather, gather]
    rcases h pos with ⟨e, kept, ok, he⟩ | he
    · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
    rw [he]
    split
    · exact .inr rfl
    · exact .inr rfl
    next value next first hstep =>
      split
      · exact .inr rfl
      rcases ih next with ⟨e, kept, ok, hn⟩ | hn
      · rw [hn]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
      · rw [hn]; exact .inr rfl

theorem gatherThrough_stableExcept {α : Type} {step step' : Nat → Reply α} (done : α → Bool)
    (h : ∀ p, StableExcept allow (step p) (step' p)) (pos fuel : Nat) :
    StableExcept allow (gatherThrough done step pos fuel) (gatherThrough done step' pos fuel) := by
  induction fuel generalizing pos with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [gatherThrough, gatherThrough]
    rcases h pos with ⟨e, kept, ok, he⟩ | he
    · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
    rw [he]
    split
    · exact .inr rfl
    next value next first hstep =>
      split
      · exact .inr rfl
      split
      · exact .inr rfl
      rcases ih next with ⟨e, kept, ok, hn⟩ | hn
      · rw [hn]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
      · rw [hn]; exact .inr rfl

theorem eval_stableExcept {Out owner α} (src : Source) {call call' : Call Out}
    (h : ∀ r ctx p, StableExcept allow (call r ctx p) (call' r ctx p))
    (ctx : Context) (pos : Nat) (term : Form Out owner α) :
    StableExcept allow (eval src call ctx pos term) (eval src call' ctx pos term) := by
  induction term generalizing ctx pos with
  | here | context | source | peek | numberAhead | stringAhead | malformedToken | tok | name => exact .inr rfl
  | ref r => exact h r ctx pos
  | within scope _ ih => exact ih (ctx.enter scope) pos
  | many a ih => exact gather_stableExcept (ih ctx) pos _
  | through done a ih => exact gatherThrough_stableExcept done (ih ctx) pos _
  | seq a b ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with ⟨e, kept, ok, he⟩ | he
    · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib ctx next with ⟨e, kept, ok, hn⟩ | hn
      · rw [hn]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
      · rw [hn]; exact .inr rfl
  | scopedSeq scope a b ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with ⟨e, kept, ok, he⟩ | he
    · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib (ctx.enter (scope x)) next with ⟨e, kept, ok, hn⟩ | hn
      · rw [hn]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
      · rw [hn]; exact .inr rfl
  | suffix _ _ _ ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with ⟨e, kept, ok, he⟩ | he
    · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      split
      · rcases ib ctx next with ⟨e, kept, ok, hn⟩ | hn
        · rw [hn]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
        · rw [hn]; exact .inr rfl
      · exact .inr rfl
  | choice a b ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with ⟨e, kept, ok, he⟩ | he
    · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
    rw [he]
    split
    · exact ib ctx pos
    · exact .inr rfl
  | tag name a ih =>
    rw [eval, eval]
    split
    · rcases ih ctx pos with ⟨e, kept, ok, he⟩ | he
      · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
      · rw [he]; exact .inr rfl
    · exact .inr rfl
  | map _ _ ih | guard _ _ ih | validate _ _ ih | attempt _ ih | look _ ih | observe _ ih | cut _ ih =>
    rw [eval, eval]
    rcases ih ctx pos with ⟨e, kept, ok, he⟩ | he
    · rw [he]; refine .inl ⟨e, kept, ok, ?_⟩; cases kept <;> rfl
    · rw [he]; exact .inr rfl

theorem runFrom_stableExcept {Out} {g g' : Grammar Out}
    (same : ∀ r body, g r = some body → g' r = some body)
    (missing : ∀ r, g r = none → allow (.pending r) ∨ g' r = none)
    (src : Source) (depth extra : Nat) (fuel : extra = 0 ∨ allow .exhausted)
    (entry : Option Nat) (r : Rule) (ctx : Context) (pos : Nat) :
    StableExcept allow (runFrom g src depth entry r ctx pos)
      (runFrom g' src (depth + extra) entry r ctx pos) := by
  induction depth generalizing entry r ctx pos with
  | zero =>
    rcases fuel with rfl | ha
    · exact .inr rfl
    · exact .inl ⟨_, .exhausted, ha, rfl⟩
  | succ n ih =>
    simp only [Nat.succ_add, runFrom]
    cases hg : g r with
    | none =>
      rcases missing r hg with ha | hn
      · exact .inl ⟨_, .pending r, ha, rfl⟩
      · rw [hn]; exact .inr rfl
    | some body =>
      rw [same r body hg]
      exact eval_stableExcept src (ih _) ctx pos _

end Spec.TypeScript.Initial
