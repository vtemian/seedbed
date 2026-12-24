import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

structure Ranks where
  rank : Rule → Nat
  strict : Rule → Bool
  levels : Nat
  bound : ∀ r, rank r < levels

def advances {Out owner} (d : Ranks) : {α : Type} → Form Out owner α → Bool
  | _, .here | _, .context | _, .source | _, .peek _ | _, .numberAhead | _, .stringAhead | _, .malformedToken
  | _, .many _ | _, .look _ | _, .observe _ => false
  | _, .tok _ _ | _, .name _ _ | _, .through _ _ => true
  | _, .ref r => d.strict r
  | _, .within _ a => advances d a
  | _, .seq a b | _, .scopedSeq _ a b => advances d a || advances d b
  | _, .suffix _ a _ => advances d a
  | _, .choice a b => advances d a && advances d b
  | _, .map _ a | _, .guard _ a | _, .validate _ a | _, .tag _ a | _, .cut a | _, .attempt a =>
    advances d a

def guarded {Out owner} (d : Ranks) (g : Grammar Out) (after : Bool) : {α : Type} → Form Out owner α → Bool
  | _, .here | _, .context | _, .source | _, .peek _ | _, .numberAhead | _, .stringAhead | _, .malformedToken
  | _, .tok _ _ | _, .name _ _ => true
  | _, .ref s => (g s).isSome && (after || decide (d.rank s < d.rank owner))
  | _, .within _ a => guarded d g after a
  | _, .seq a b | _, .scopedSeq _ a b | _, .suffix _ a b =>
    guarded d g after a && guarded d g (after || advances d a) b
  | _, .choice a b => guarded d g after a && guarded d g after b
  | _, .many a | _, .through _ a => advances d a && guarded d g after a
  | _, .map _ a | _, .guard _ a | _, .validate _ a | _, .tag _ a | _, .cut a | _, .attempt a
  | _, .look a | _, .observe a => guarded d g after a

def Settled {α : Type} (len p : Nat) (must : Bool) : Reply α → Prop
  | .hit _ q _ => p ≤ q ∧ q ≤ len ∧ (must = true → p < q)
  | .fail .miss | .fail (.lexical _) | .fail (.syntaxError _) => True
  | .fail _ => False

theorem Settled.weaken {α len p a b} {x : Reply α}
    (h : Settled len p a x) (implies : b = true → a = true) : Settled len p b x := by
  cases x with
  | fail reason => cases reason <;> exact h
  | hit => exact ⟨h.1, h.2.1, fun hb => h.2.2 (implies hb)⟩

theorem gather_settled {α : Type} {len p n : Nat} {step : Nat → Reply α}
    (hs : ∀ q, p ≤ q → q ≤ len → Settled len q true (step q))
    (hp : p ≤ len) (hn : len - p < n) : Settled len p false (gather step p n) := by
  induction n generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    have h := hs p (Nat.le_refl _) hp
    rw [gather]
    cases he : step p with
    | fail reason =>
      rw [he] at h
      cases reason
      · exact ⟨Nat.le_refl _, hp, by simp⟩
      all_goals exact h
    | hit v q first =>
      rw [he, Settled] at h
      have hq := h.2.2 rfl
      have hb := h.2.1
      have hlt : len - q < n := Nat.lt_of_lt_of_le
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hq hb) hq) (Nat.le_of_lt_succ hn)
      have hr := ih (fun r hl => hs r (Nat.le_trans h.1 hl)) hb hlt
      simp only [Nat.not_le_of_lt hq, ↓reduceIte]
      cases hg : gather step q n with
      | fail reason => rw [hg] at hr; cases reason <;> exact hr
      | hit vs t rest =>
        rw [hg, Settled] at hr
        exact ⟨Nat.le_trans h.1 hr.1, hr.2.1, by simp⟩

theorem gatherThrough_settled {α : Type} {len p n : Nat} {done : α → Bool} {step : Nat → Reply α}
    (hs : ∀ q, p ≤ q → q ≤ len → Settled len q true (step q))
    (hp : p ≤ len) (hn : len - p < n) : Settled len p true (gatherThrough done step p n) := by
  induction n generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    have h := hs p (Nat.le_refl _) hp
    rw [gatherThrough]
    cases he : step p with
    | fail reason => rw [he] at h; cases reason <;> exact h
    | hit v q first =>
      rw [he, Settled] at h
      have hq := h.2.2 rfl
      simp only [Nat.not_le_of_lt hq, ↓reduceIte]
      split
      · exact h
      have hlt : len - q < n := Nat.lt_of_lt_of_le
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hq h.2.1) hq) (Nat.le_of_lt_succ hn)
      have hr := ih (fun r hl => hs r (Nat.le_trans h.1 hl)) h.2.1 hlt
      cases hg : gatherThrough done step q n with
      | fail reason => rw [hg] at hr; cases reason <;> exact hr
      | hit =>
        rw [hg, Settled] at hr
        exact ⟨Nat.le_trans h.1 hr.1, hr.2.1, fun _ => Nat.lt_of_lt_of_le hq hr.1⟩

end Spec.TypeScript.Initial
