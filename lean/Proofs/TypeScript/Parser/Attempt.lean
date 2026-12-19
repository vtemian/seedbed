import Proofs.TypeScript.Parser.Sequence
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def attemptReply {α : Type} (ans : Reply α) : Reply α :=
  match ans with
  | .fail reason => .fail reason.speculate
  | other => other

theorem eval_attempt {α : Type} {Out : Rule → Type} {r : Rule} (src : Source)
    (call : Call Out) (ctx : Context) (pos : Nat) (a : Form Out r α) :
    eval src call ctx pos (.attempt a) = attemptReply (eval src call ctx pos a) := by
  rw [eval]
  rfl

theorem Parser.parser_attempt_spec {A B : Type} {last : A → Nat} {rel : Parser → A → B → Prop}
    {s t : Parser} {r : Outcome A} {ans : Reply B}
    (h : Post false last rel s r t ans) (hv : s.log.Valid) :
    t.attempt s.log.live r ⦃ r out => Post true last rel s r out (attemptReply ans) ⦄ := by
  obtain ⟨hm, ht, ha, hl, hr⟩ := h
  cases r with
  | Ok p =>
    obtain ⟨v, tr, rfl, hp, he⟩ := hr
    simp [Parser.attempt]
    exact Parser.parser_finish_spec ⟨hm, ht, ha, hl, v, tr, rfl, hp, he⟩ hv
  | Err e =>
    cases e <;> simp [Parser.attempt] <;>
      refine Parser.parser_finish_spec ⟨hm, ht, ha, hl, ?_⟩ hv
    case Miss => exact ⟨hr.1, by rw [hr.2]; rfl⟩
    case TooLarge => exact hr
    case Exhausted => rw [hr]; rfl
    all_goals exact ⟨by simp, by rw [hr]; rfl⟩

end seedbed_typescript.parser
