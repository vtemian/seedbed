import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

def Stable {α : Type} (x y : Reply α) : Prop := x = .fail .exhausted ∨ x = y

theorem gather_stable {α : Type} {step step' : Nat → Reply α} (h : ∀ p, Stable (step p) (step' p))
    (pos fuel : Nat) : Stable (gather step pos fuel) (gather step' pos fuel) := by
  induction fuel generalizing pos with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [gather, gather]
    rcases h pos with he | he
    · rw [he]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    · exact .inr rfl
    next value next first hstep =>
      split
      · exact .inr rfl
      rcases ih next with hn | hn
      · rw [hn]; exact .inl rfl
      · rw [hn]; exact .inr rfl

theorem gatherThrough_stable {α : Type} {step step' : Nat → Reply α} (done : α → Bool)
    (h : ∀ p, Stable (step p) (step' p)) (pos fuel : Nat) :
    Stable (gatherThrough done step pos fuel) (gatherThrough done step' pos fuel) := by
  induction fuel generalizing pos with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [gatherThrough, gatherThrough]
    rcases h pos with he | he
    · rw [he]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    next value next first hstep =>
      split
      · exact .inr rfl
      split
      · exact .inr rfl
      rcases ih next with hn | hn
      · rw [hn]; exact .inl rfl
      · rw [hn]; exact .inr rfl

theorem eval_stable {Out owner α} (src : Source) {call call' : Call Out}
    (h : ∀ r ctx p, Stable (call r ctx p) (call' r ctx p))
    (ctx : Context) (pos : Nat) (term : Form Out owner α) :
    Stable (eval src call ctx pos term) (eval src call' ctx pos term) := by
  induction term generalizing ctx pos with
  | here | context | source | peek | numberAhead | stringAhead | malformedToken | tok | name => exact .inr rfl
  | ref r => exact h r ctx pos
  | within scope _ ih => exact ih (ctx.enter scope) pos
  | many a ih => exact gather_stable (ih ctx) pos _
  | through done a ih => exact gatherThrough_stable done (ih ctx) pos _
  | seq a b ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with he | he
    · rw [he]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib ctx next with hn | hn
      · rw [hn]; exact .inl rfl
      · rw [hn]; exact .inr rfl
  | scopedSeq scope a b ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with he | he
    · rw [he]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib (ctx.enter (scope x)) next with hn | hn
      · rw [hn]; exact .inl rfl
      · rw [hn]; exact .inr rfl
  | suffix _ _ _ ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with he | he
    · rw [he]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      split
      · rcases ib ctx next with hn | hn
        · rw [hn]; exact .inl rfl
        · rw [hn]; exact .inr rfl
      · exact .inr rfl
  | choice a b ia ib =>
    rw [eval, eval]
    rcases ia ctx pos with he | he
    · rw [he]; exact .inl rfl
    rw [he]
    split
    · exact ib ctx pos
    · exact .inr rfl
  | tag name a ih =>
    rw [eval, eval]
    split
    · rcases ih ctx pos with he | he
      · rw [he]; exact .inl rfl
      · rw [he]; exact .inr rfl
    · exact .inr rfl
  | map _ _ ih | guard _ _ ih | validate _ _ ih | attempt _ ih | look _ ih | observe _ ih | cut _ ih =>
    rw [eval, eval]
    rcases ih ctx pos with he | he
    · rw [he]; exact .inl rfl
    · rw [he]; exact .inr rfl

theorem runFrom_stable {Out} (grammar : Grammar Out) (src : Source) (depth extra : Nat)
    (entry : Option Nat) (r : Rule) (ctx : Context) (pos : Nat) :
    Stable (runFrom grammar src depth entry r ctx pos)
      (runFrom grammar src (depth + extra) entry r ctx pos) := by
  induction depth generalizing entry r ctx pos with
  | zero => exact .inl rfl
  | succ n ih =>
    simp only [Nat.succ_add, runFrom]
    split
    · exact .inr rfl
    · exact eval_stable src (ih _) ctx pos _

theorem run_stable {Out} (grammar : Grammar Out) (src : Source) (depth extra : Nat)
    (r : Rule) (ctx : Context) (pos : Nat) :
    Stable (run grammar src depth r ctx pos) (run grammar src (depth + extra) r ctx pos) :=
  runFrom_stable grammar src depth extra none r ctx pos

theorem run_mono {Out} {grammar : Grammar Out} {src : Source} {depth more : Nat}
    {r : Rule} {ctx : Context} {pos : Nat} (hd : depth ≤ more)
    (h : run grammar src depth r ctx pos ≠ .fail .exhausted) :
    run grammar src more r ctx pos = run grammar src depth r ctx pos := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact ((run_stable grammar src depth extra r ctx pos).resolve_left h).symm

theorem runFile_mono {Out} {grammar : Grammar Out} {src : Source} {ctx : Context} {depth more : Nat}
    (hd : depth ≤ more) (h : runFile grammar src ctx depth ≠ .fail .exhausted) :
    runFile grammar src ctx more = runFile grammar src ctx depth := by
  have hn : run grammar src depth .file ctx 0 ≠ .fail .exhausted := by
    intro he
    exact h (by rw [runFile, he])
  rw [runFile, runFile, run_mono hd hn]

end Spec.TypeScript.Initial
