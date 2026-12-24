import Proofs.TypeScript.Parser.Cut
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem cut_ne_miss {A : Type} (pos : Nat) (ans : Reply A) : cutReply pos ans ≠ .fail .miss := by
  cases ans with
  | hit => simp [cutReply]
  | fail reason => cases reason <;> simp [cutReply]

def cutError (pos : Usize) : error.ParseError → error.ParseError
  | .Miss => .SyntaxError pos
  | other => other

theorem Post.bindCut {A B C D : Type} {m : Computation A} {k : Outcome A × Parser → Computation C}
    {c : Bool} {last : A → Nat} {last' : C → Nat}
    {rel : Parser → A → B → Prop} {rel' : Parser → C → D → Prop}
    {s : Parser} {first : Reply B} {next : B → Nat → Reply D}
    (pos : Usize) (hm : m ⦃ r t => Post c last rel s r t first ⦄)
    (hprop : ∀ e t, k (.Err e, t) = ok (.Err (cutError pos e), t))
    (hok : ∀ a t v tr, t.mode = s.mode → t.log.Valid →
      s.arena.nodes.val <+: t.arena.nodes.val → first = .hit v (last a) tr → rel t a v →
      k (.Ok a, t) ⦃ r out => Post false last' rel' t r out (next v (last a)) ⦄) :
    Std.bind m k ⦃ r out =>
      Post false last' rel' s r out (bindReply (cutReply pos.val first) next) ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, t⟩ ⟨hmode, hv, ha, hl, hr⟩
  cases r with
  | Err e =>
    rw [hprop, WP.spec_ok]
    refine ⟨hmode, hv, ha, hl, ?_⟩
    cases e <;> simp only [cutError] at hr ⊢
    case Miss => simp [bindReply, cutReply, hr.2]
    case TooLarge => exact hr
    all_goals simp [bindReply, cutReply, hr]
  | Ok a =>
    obtain ⟨v, tr, he, hv', ht⟩ := hr
    apply WP.spec_mono (hok a t v tr hmode hv ha he hv')
    rintro ⟨r, out⟩ h
    rw [he]
    exact h.prepend (q := last a) hmode ha hl ht

end seedbed_typescript.parser
