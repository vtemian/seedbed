import Spec.TypeScript.EvalDepth
import Spec.TypeScript.Full.ReadInput

namespace Spec.TypeScript.Full.Read

open Initial

theorem eval_stable {Out owner α} (src : Input) {call call' : Call Out}
    (h : ∀ r ctx p, Stable (call r ctx p) (call' r ctx p))
    (ctx : Context) (pos : Nat) (term : Form Out owner α) :
    Stable (Doc.eval src.entry src.bytes call ctx pos term)
      (Doc.eval src.entry src.bytes call' ctx pos term) := by
  induction term generalizing ctx pos with
  | here | context | source | peek | numberAhead | stringAhead | malformedToken | tok | name => exact .inr rfl
  | ref r => exact h r ctx pos
  | within scope _ ih => exact ih (ctx.enter scope) pos
  | many a ih => exact gather_stable (ih ctx) pos _
  | through done a ih => exact gatherThrough_stable done (ih ctx) pos _
  | seq a b ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with hr | he
    · rw [hr]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib ctx next with hr | eq
      · rw [hr]; exact .inl rfl
      · rw [eq]; exact .inr rfl
  | scopedSeq scope a b ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with hr | he
    · rw [hr]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      rcases ib (ctx.enter (scope x)) next with hr | eq
      · rw [hr]; exact .inl rfl
      · rw [eq]; exact .inr rfl
  | suffix _ _ _ ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with hr | he
    · rw [hr]; exact .inl rfl
    rw [he]
    split
    · exact .inr rfl
    next x next first hstep =>
      split
      · rcases ib ctx next with hr | eq
        · rw [hr]; exact .inl rfl
        · rw [eq]; exact .inr rfl
      · exact .inr rfl
  | choice a b ia ib =>
    rw [Doc.eval, Doc.eval]
    rcases ia ctx pos with hr | he
    · rw [hr]; exact .inl rfl
    rw [he]
    split
    · exact ib ctx pos
    · exact .inr rfl
  | tag label a ih =>
    rw [Doc.eval, Doc.eval]
    split
    · rcases ih ctx pos with hr | he
      · rw [hr]; exact .inl rfl
      · rw [he]; exact .inr rfl
    · exact .inr rfl
  | map _ _ ih | guard _ _ ih | validate _ _ ih | attempt _ ih | look _ ih | observe _ ih | cut _ ih =>
    rw [Doc.eval, Doc.eval]
    rcases ih ctx pos with hr | he
    · rw [hr]; exact .inl rfl
    · rw [he]; exact .inr rfl

theorem run_mono {Out} {grammar : Grammar Out} {src : Input} {depth more : Nat}
    {r : Rule} {ctx : Context} {pos : Nat} (hd : depth ≤ more)
    (h : run grammar src depth r ctx pos ≠ .fail .exhausted) :
    run grammar src more r ctx pos = run grammar src depth r ctx pos := by
  rcases src with ⟨bytes, _ | start, lang⟩
  · rw [run_plain] at h
    rw [run_plain, run_plain]
    exact Initial.run_mono hd h
  rw [run_some] at h
  rw [run_some, run_some]
  generalize JavaScript.specialize lang grammar = grammar at h ⊢
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hd
  suffices stable : Stable (Doc.run grammar bytes depth (some start) r ctx pos)
      (Doc.run grammar bytes (depth + extra) (some start) r ctx pos) from
    (stable.resolve_left h).symm
  clear h hd
  induction depth generalizing r ctx pos with
  | zero => exact .inl rfl
  | succ depth ih =>
    simp only [Nat.succ_add, Doc.run]
    cases hg : grammar r with
    | none => exact .inr rfl
    | some body =>
      exact eval_stable ⟨bytes, some start, lang⟩
        (fun r c p => ih (r := r) (ctx := c) (pos := p)) ctx pos body

theorem depth_stable {Out} (g : Grammar Out) (src : Input) (depth extra : Nat)
    (r : Rule) (ctx : Context) (pos : Nat) :
    Stable (run g src depth r ctx pos) (run g src (depth + extra) r ctx pos) := by
  by_cases h : run g src depth r ctx pos = .fail .exhausted
  · exact .inl h
  · exact .inr (run_mono (Nat.le_add_right _ _) h).symm

end Spec.TypeScript.Full.Read
