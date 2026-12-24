import Spec.TypeScript.EvalDepth
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {owner : Rule} {α : Type} {src : Source} {ctx : Context} {pos : Nat}
  {grammar : Grammar Out} {depth more : Nat} {a : Form Out owner α}

theorem eval_mono (hd : depth ≤ more)
    (h : eval src (run grammar src depth) ctx pos a ≠ .fail .exhausted) :
    eval src (run grammar src more) ctx pos a = eval src (run grammar src depth) ctx pos a := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact ((eval_stable src (run_stable grammar src depth extra) ctx pos a).resolve_left h).symm

theorem look_replay {call : Call Out} (a : Form Out owner α) :
    eval src call ctx pos (.choice (.map Prod.snd (.seq (.look a) a)) a) =
      eval src call ctx pos a := by
  rw [eval_choice, eval, eval, eval]
  cases h : eval src call ctx pos a with
  | hit => simp [h, choiceReply, Derivation.append]
  | fail reason => cases reason <;> rfl

theorem attempt_replay {call : Call Out} (a : Form Out owner α) :
    eval src call ctx pos (.choice (.attempt a) a) = eval src call ctx pos a := by
  rw [eval_choice, eval_attempt]
  cases eval src call ctx pos a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

theorem look_replay_mono (hd : depth ≤ more)
    (h : eval src (run grammar src depth) ctx pos (.look a) ≠ .fail .exhausted) :
    eval src (run grammar src more) ctx pos a = eval src (run grammar src depth) ctx pos a := by
  apply eval_mono hd
  intro he
  exact h (by rw [eval, he]; rfl)

theorem attempt_replay_mono (hd : depth ≤ more)
    (h : eval src (run grammar src depth) ctx pos (.attempt a) ≠ .fail .exhausted) :
    eval src (run grammar src more) ctx pos a = eval src (run grammar src depth) ctx pos a := by
  apply eval_mono hd
  intro he
  exact h (by rw [eval, he]; rfl)

theorem negative_replay_mono (hd : depth ≤ more)
    (h : eval src (run grammar src depth) ctx pos (.negative a) ≠ .fail .exhausted) :
    eval src (run grammar src more) ctx pos a = eval src (run grammar src depth) ctx pos a := by
  apply eval_mono hd
  intro he
  exact h (by rw [eval_negative, he]; rfl)

end Spec.TypeScript.Initial
