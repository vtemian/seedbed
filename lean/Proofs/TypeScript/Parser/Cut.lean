import Proofs.TypeScript.Parser.Sequence
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def cutReply {α : Type} (pos : Nat) (ans : Reply α) : Reply α :=
  match ans with
  | .fail .miss => .fail (.syntaxError pos)
  | other => other

theorem eval_cut {α : Type} {Out : Rule → Type} {r : Rule} (src : Source)
    (call : Call Out) (ctx : Context) (pos : Nat) (a : Form Out r α) :
    eval src call ctx pos (.cut a) = cutReply pos (eval src call ctx pos a) := by
  rw [eval]
  rfl

variable {A B : Type} {c : Bool} {last : A → Nat} {rel : Parser → A → B → Prop}

theorem cut_spec {s t : Parser} {r : Outcome A} {ans : Reply B} (pos : Usize)
    (h : Post c last rel s r t ans) :
    error.cut r pos ⦃ r' => Post true last rel s r' t (cutReply pos.val ans) ⦄ := by
  obtain ⟨hm, hv, ha, hl, hr⟩ := h
  cases r with
  | Ok p =>
    obtain ⟨v, tr, rfl, hp, ht⟩ := hr
    simp [error.cut]
    exact ⟨hm, hv, ha, hl, v, tr, rfl, hp, ht⟩
  | Err e =>
    cases e <;> simp [error.cut] <;> refine ⟨hm, hv, ha, hl, ?_⟩
    case Miss => rw [hr.2]; rfl
    case TooLarge => exact hr
    all_goals rw [hr]; rfl

theorem Post.cut {m : Computation A} {s : Parser} {ans : Reply B} (pos : Usize)
    (h : m ⦃ r t => Post c last rel s r t ans ⦄) :
    (do
      let (r, t) ← m
      let result ← error.cut r pos
      ok (result, t)) ⦃ r t => Post true last rel s r t (cutReply pos.val ans) ⦄ := by
  apply WP.spec_bind h
  rintro ⟨r, t⟩ hr
  apply WP.spec_bind (cut_spec pos hr)
  intro result hresult
  simpa only [WP.spec_ok, WP.uncurry'_pair] using hresult

end seedbed_typescript.parser
