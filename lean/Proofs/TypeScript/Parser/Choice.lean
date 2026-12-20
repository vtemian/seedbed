import Proofs.TypeScript.Parser.Build
import Proofs.TypeScript.Parser.Sequence
import Proofs.TypeScript.Parser.Take
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def choiceReply {α : Type} (first second : Reply α) : Reply α :=
  match first with
  | .fail .miss => second
  | other => other

theorem eval_choice {α : Type} {Out : Rule → Type} {r : Rule} (src : Source)
    (call : Call Out) (ctx : Context) (pos : Nat) (a b : Form Out r α) :
    eval src call ctx pos (.choice a b) =
      choiceReply (eval src call ctx pos a) (eval src call ctx pos b) := by
  rw [eval]
  rfl

theorem Post.choice {A B : Type} {m : Computation A} {k : Outcome A × Parser → Computation A}
    {last : A → Nat} {rel : Parser → A → B → Prop} {s : Parser} {first second : Reply B}
    (hm : m ⦃ r t => Post true last rel s r t first ⦄)
    (hprop : ∀ r t, r ≠ .Err .Miss → k (r, t) = ok (r, t))
    (hmiss : ∀ t, t.mode = s.mode → t.log.Valid → s.arena.nodes.val <+: t.arena.nodes.val →
      k (.Err .Miss, t) ⦃ r out => Post true last rel t r out second ⦄) :
    Std.bind m k ⦃ r out => Post true last rel s r out (choiceReply first second) ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, t⟩ ⟨hmode, hv, ha, hl, hr⟩
  by_cases he : r = .Err .Miss
  · subst r
    obtain ⟨ht, rfl⟩ := hr
    apply WP.spec_mono (hmiss t hmode hv ha)
    rintro ⟨r, out⟩ ⟨hm', vo, ha', hl', hr'⟩
    refine ⟨hm'.trans hmode, vo, ha.trans ha', hl.trans hl', ?_⟩
    rw [← ht rfl]
    exact hr'
  · rw [hprop r t he, WP.spec_ok]
    refine ⟨hmode, hv, ha, hl, ?_⟩
    cases r with
    | Ok p =>
      obtain ⟨v, tr, rfl, hp, ht⟩ := hr
      exact ⟨v, tr, rfl, hp, ht⟩
    | Err e =>
      cases e
      case Miss => contradiction
      case TooLarge => exact hr
      all_goals rw [hr]; rfl

end seedbed_typescript.parser
