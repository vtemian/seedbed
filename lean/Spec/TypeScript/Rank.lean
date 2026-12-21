import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

def rank : Rule → Nat
  | .file => 9
  | .statement => 8
  | .expression | .concise_body => 7
  | .assignment_expression => 6
  | .conditional_expression => 5
  | .shift => 4
  | .multiplicative => 3
  | .left_hand_side => 2
  | .primary_expression | .arrow_function => 1
  | _ => 0

def strict (r : Rule) : Bool := decide (r ≠ .file)

def advances {Out owner} : {α : Type} → Form Out owner α → Bool
  | _, .here | _, .peek _ | _, .many _ | _, .look _ => false
  | _, .tok _ _ | _, .name _ _ => true
  | _, .ref r => strict r
  | _, .within _ a => advances a
  | _, .seq a b => advances a || advances b
  | _, .choice a b => advances a && advances b
  | _, .map _ a | _, .guard _ a | _, .tag _ a | _, .cut a | _, .attempt a => advances a

def guarded {Out owner} (g : Grammar Out) (after : Bool) : {α : Type} → Form Out owner α → Bool
  | _, .here | _, .peek _ | _, .tok _ _ | _, .name _ _ => true
  | _, .ref s => (g s).isSome && (after || decide (rank s < rank owner))
  | _, .within _ a => guarded g after a
  | _, .seq a b => guarded g after a && guarded g (after || advances a) b
  | _, .choice a b => guarded g after a && guarded g after b
  | _, .many a => advances a && guarded g after a
  | _, .map _ a | _, .guard _ a | _, .tag _ a | _, .cut a | _, .attempt a | _, .look a =>
    guarded g after a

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

end Spec.TypeScript.Initial
