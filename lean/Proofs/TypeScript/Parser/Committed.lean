import Proofs.TypeScript.Parser.Sequence
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem bindReply_ne_miss {A B : Type} {first : Reply A} {next : A → Nat → Reply B}
    (h : first ≠ .fail .miss) (hn : ∀ v q, next v q ≠ .fail .miss) :
    bindReply first next ≠ .fail .miss := by
  cases first with
  | fail reason => simpa only [bindReply, ne_eq, Reply.fail.injEq] using h
  | hit v q tr =>
    specialize hn v q
    cases he : next v q <;> simp [bindReply, he] at hn ⊢
    exact hn

theorem Post.bindCommitted {A B C D : Type} {m : Computation A}
    {k : Outcome A × Parser → Computation C} {last : A → Nat} {last' : C → Nat}
    {rel : Parser → A → B → Prop} {rel' : Parser → C → D → Prop}
    {s : Parser} {first : Reply B} {next : B → Nat → Reply D}
    (hm : m ⦃ r t => Post true last rel s r t first ⦄)
    (hcommit : ∀ v q, next v q ≠ .fail .miss)
    (hprop : ∀ e t, k (.Err e, t) = ok (.Err e, t))
    (hok : ∀ a t v tr, t.mode = s.mode → t.log.Valid →
      s.arena.nodes.val <+: t.arena.nodes.val → first = .hit v (last a) tr → rel t a v →
      k (.Ok a, t) ⦃ r out => Post false last' rel' t r out (next v (last a)) ⦄) :
    Std.bind m k ⦃ r out => Post true last' rel' s r out (bindReply first next) ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, t⟩ ⟨hmode, hv, ha, hl, hr⟩
  cases r with
  | Err e =>
    rw [hprop, WP.spec_ok]
    refine ⟨hmode, hv, ha, hl, ?_⟩
    cases e with
    | Miss => exact ⟨hr.1, by rw [hr.2]; rfl⟩
    | TooLarge => exact hr
    | Lexical _ | SyntaxError _ | Exhausted => rw [hr]; rfl
  | Ok a =>
    obtain ⟨v, tr, he, hv', ht⟩ := hr
    apply WP.spec_mono (hok a t v tr hmode hv ha he hv')
    rintro ⟨r, out⟩ h
    rw [he]
    refine (h.prepend (q := last a) hmode ha hl ht).close ?_
    rintro rfl
    obtain ⟨_, _, _, _, _, hmiss⟩ := h
    exact hcommit v (last a) hmiss

end seedbed_typescript.parser
