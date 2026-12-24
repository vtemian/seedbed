import Spec.TypeScript.Progress

namespace Spec.TypeScript.Initial

def NeverPending {α : Type} : Reply α → Prop
  | .fail (.pending _) => False
  | _ => True

theorem NeverPending.ne {α : Type} {a : Reply α} (h : NeverPending a) (r : Rule) :
    a ≠ .fail (.pending r) := by
  intro he
  rw [he] at h
  exact h

private theorem gather_ready {α : Type} {step : Nat → Reply α}
    (ready : ∀ q, NeverPending (step q)) (p n : Nat) :
    NeverPending (gather step p n) := by
  induction n generalizing p with
  | zero => exact True.intro
  | succ n ih =>
    rw [gather]
    have h := ready p
    cases he : step p with
    | fail why => rw [he] at h; cases why <;> exact h
    | hit x q tr =>
      by_cases stalled : q ≤ p
      · simp [stalled, NeverPending]
      simp only [ite_eq_right stalled]
      have tail := ih q
      cases ht : gather step q n with
      | fail why => rw [ht] at tail; cases why <;> exact tail
      | hit => exact True.intro

private theorem through_ready {α : Type} {step : Nat → Reply α}
    (ready : ∀ q, NeverPending (step q)) (done : α → Bool) (p n : Nat) :
    NeverPending (gatherThrough done step p n) := by
  induction n generalizing p with
  | zero => exact True.intro
  | succ n ih =>
    rw [gatherThrough]
    have h := ready p
    cases he : step p with
    | fail why => rw [he] at h; cases why <;> exact h
    | hit x q tr =>
      by_cases stalled : q ≤ p
      · simp [stalled, NeverPending]
      simp only [ite_eq_right stalled]
      split
      · exact True.intro
      have tail := ih q
      cases ht : gatherThrough done step q n with
      | fail why => rw [ht] at tail; cases why <;> exact tail
      | hit => exact True.intro

theorem eval_never_pending {d : Ranks} {Out owner α} {g : Grammar Out}
    {src : Source} {call : Call Out} {p : Nat} {after : Bool}
    (ready : ∀ r ctx pos, (g r).isSome = true → NeverPending (call r ctx pos))
    (ctx : Context) (e : Form Out owner α) (guardedBody : guarded d g after e = true) :
    NeverPending (eval src call ctx p e) := by
  induction e generalizing ctx p after <;> rw [eval] <;> rw [guarded] at guardedBody
  case here | context | source => exact True.intro
  case peek | numberAhead | stringAhead | malformedToken => split <;> exact True.intro
  case tok =>
    split
    · exact True.intro
    · split <;> exact True.intro
  case name =>
    split
    · exact True.intro
    · split
      · split <;> exact True.intro
      · exact True.intro
  case ref r => exact ready r ctx p (Bool.and_eq_true_iff.mp guardedBody).1
  case within scope _ ih => exact ih (ctx.enter scope) guardedBody
  case many a ih =>
    apply gather_ready
    intro q
    exact ih ctx (Bool.and_eq_true_iff.mp guardedBody).2
  case through done _ ih =>
    apply through_ready
    intro q
    exact ih ctx (Bool.and_eq_true_iff.mp guardedBody).2
  case seq a b ia ib =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp guardedBody
    have left := ia (p := p) ctx hl
    split
    next why he => rw [he] at left; cases why <;> exact left
    next x q tr he =>
      have right := ib (p := q) ctx hr
      cases ht : eval src call ctx q b with
      | fail why => rw [ht] at right; cases why <;> exact right
      | hit => exact True.intro
  case scopedSeq scope a b ia ib =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp guardedBody
    have left := ia (p := p) ctx hl
    split
    next why he => rw [he] at left; cases why <;> exact left
    next x q tr he =>
      have right := ib (p := q) (ctx.enter (scope x)) hr
      cases ht : eval src call (ctx.enter (scope x)) q b with
      | fail why => rw [ht] at right; cases why <;> exact right
      | hit => exact True.intro
  case suffix _ a b ia ib =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp guardedBody
    have left := ia (p := p) ctx hl
    split
    next why he => rw [he] at left; cases why <;> exact left
    next x q tr he =>
      split
      · have right := ib (p := q) ctx hr
        cases ht : eval src call ctx q b with
        | fail why => rw [ht] at right; cases why <;> exact right
        | hit => exact True.intro
      · exact True.intro
  case choice a b ia ib =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp guardedBody
    split
    · exact ib ctx hr
    · exact ia ctx hl
  case tag label a ih =>
    split
    · have h := ih (p := p) ctx guardedBody
      cases he : eval src call ctx p a with
      | fail why => rw [he] at h; cases why <;> exact h
      | hit => exact True.intro
    · exact True.intro
  case guard f a ih | validate f a ih =>
    have h := ih (p := p) ctx guardedBody
    cases he : eval src call ctx p a with
    | fail why => rw [he] at h; cases why <;> exact h
    | hit => simp only; split <;> exact True.intro
  all_goals
    rename_i a ih
    have h := ih (p := p) ctx guardedBody
    cases he : eval src call ctx p a with
    | fail why => rw [he] at h; cases why <;> exact h
    | hit => exact True.intro

theorem Ranks.runFrom_never_pending {Out : Rule → Type} {d : Ranks} {g : Grammar Out}
    (valid : ∀ r, d.checked g r = true) {src : Source} (depth : Nat) (entry : Option Nat)
    {r : Rule} (present : (g r).isSome = true) (ctx : Context) (p : Nat) :
    NeverPending (runFrom g src depth entry r ctx p) := by
  induction depth generalizing r ctx p entry with
  | zero => exact True.intro
  | succ depth ih =>
    obtain ⟨body, hb⟩ := Option.isSome_iff_exists.mp present
    have checked := valid r
    rw [Ranks.checked, hb] at checked
    simp only [runFrom, hb]
    apply eval_never_pending (d := d) (g := g) (after := false)
    · intro s c q hs
      exact ih _ hs c q
    · rw [guarded_inJSDoc]
      exact (Bool.and_eq_true_iff.mp checked).1

end Spec.TypeScript.Initial
