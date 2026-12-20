import Proofs.TypeScript.Parser.Sequence
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem opt_ne_miss {A : Type} (pos : Nat) (ans : Reply A) : optReply pos ans ≠ .fail .miss := by
  cases ans with
  | hit => simp [optReply]
  | fail reason => cases reason <;> simp [optReply]

theorem Post.bindOptional {A B C D : Type} {m : Computation A} {k : Outcome A × Parser → Computation C}
    {last : A → Nat} {last' : C → Nat} {rel : Parser → A → B → Prop} {rel' : Parser → C → D → Prop}
    {s : Parser} {first : Reply B} {next : Option B → Nat → Reply D} {pos : Nat}
    (hm : m ⦃ r t => Post true last rel s r t first ⦄)
    (hprop : ∀ e t, e ≠ .Miss → k (.Err e, t) = ok (.Err e, t))
    (hmiss : ∀ t, t.mode = s.mode → t.log.Valid → s.arena.nodes.val <+: t.arena.nodes.val →
      k (.Err .Miss, t) ⦃ r out => Post false last' rel' t r out (next none pos) ⦄)
    (hok : ∀ a t v tr, t.mode = s.mode → t.log.Valid →
      s.arena.nodes.val <+: t.arena.nodes.val → first = .hit v (last a) tr → rel t a v →
      k (.Ok a, t) ⦃ r out => Post false last' rel' t r out (next (some v) (last a)) ⦄) :
    Std.bind m k ⦃ r out => Post false last' rel' s r out
      (bindReply (optReply pos first) next) ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, t⟩ ⟨hmode, hv, ha, hl, hr⟩
  cases r with
  | Err e =>
    by_cases he : e = .Miss
    · subst e
      obtain ⟨ht, rfl⟩ := hr
      apply WP.spec_mono (hmiss t hmode hv ha)
      rintro ⟨r, out⟩ h
      exact h.prepend (q := pos) (tr := {}) hmode ha hl (by simp [ht rfl])
    · rw [hprop e t he, WP.spec_ok]
      refine ⟨hmode, hv, ha, hl, ?_⟩
      cases e
      case Miss => contradiction
      case TooLarge => exact hr
      all_goals rw [hr]; rfl
  | Ok a =>
    obtain ⟨v, tr, he, hv', ht⟩ := hr
    apply WP.spec_mono (hok a t v tr hmode hv ha he hv')
    rintro ⟨r, out⟩ h
    rw [he]
    exact h.prepend (q := last a) hmode ha hl ht

end seedbed_typescript.parser
