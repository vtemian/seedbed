import Proofs.TypeScript.Parser.Post
import Proofs.TypeScript.Parser.SequenceEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

section

variable {A B : Type} {last : A → Nat} {rel : Parser → A → B → Prop}
    {s t : Parser} {r : Outcome A} {ans : Reply B}

theorem Post.mark {c : Bool} (h : Post c last rel s r t ans)
    (owner : Rule) (label : String) (pos : Nat) :
    Post c last rel s r t (markReply owner label pos ans) := by
  obtain ⟨hm, hv, ha, hl, hr⟩ := h
  refine ⟨hm, hv, ha, hl, ?_⟩
  cases r with
  | Err e =>
    cases e with
    | Miss => exact ⟨hr.1, by rw [hr.2]; rfl⟩
    | TooLarge => exact hr
    | Lexical _ | SyntaxError _ | Exhausted => rw [hr]; rfl
  | Ok p =>
    obtain ⟨v, tr, rfl, hv, ht⟩ := hr
    exact ⟨v, { tr with marks := ⟨owner, label, pos, last p⟩ :: tr.marks }, rfl, hv, ht⟩

theorem Post.close (h : Post false last rel s r t ans) (hne : r ≠ .Err .Miss) :
    Post true last rel s r t ans := by
  cases r with
  | Ok => exact h
  | Err e => cases e <;> first | contradiction | exact h

theorem Post.rollback (h : Post false last rel s (.Err .Miss) t ans) (hv : s.log.Valid) :
    t.log.rewind s.log.live ⦃ log =>
      Post true last rel s (.Err .Miss) { t with log } ans ⦄ := by
  obtain ⟨hm, ht, ha, hl, _, he⟩ := h
  apply WP.spec_mono (trace.Trace.rollback hv ht hl)
  rintro log ⟨ho, _, hr⟩
  exact ⟨hm, ho, ha, by simpa only [hr] using List.prefix_rfl, fun _ => hr, he⟩

theorem Parser.parser_finish_spec (h : Post false last rel s r t ans) (hv : s.log.Valid) :
    t.finish s.log.live r ⦃ r out => Post true last rel s r out ans ⦄ := by
  unfold Parser.finish
  cases r with
  | Ok _ =>
    simp
    exact h.close (by simp)
  | Err e =>
    cases e with
    | Miss =>
      simp
      step with h.rollback hv as ⟨log, hl⟩
      exact hl
    | Lexical _ | SyntaxError _ | Exhausted | TooLarge =>
      simp
      exact h.close (by simp)

end

theorem Post.prepend {A B : Type} {last : A → Nat} {rel : Parser → A → B → Prop}
    {s t out : Parser} {r : Outcome A} {ans : Reply B} {tr : Derivation} {q : Nat}
    (h : Post false last rel t r out ans) (hm : t.mode = s.mode)
    (ha : s.arena.nodes.val <+: t.arena.nodes.val) (hl : s.log.tokens <+: t.log.tokens)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    Post false last rel s r out (bindReply (.hit () q tr) fun _ _ => ans) := by
  obtain ⟨hm', vo, ha', hl', hr⟩ := h
  refine ⟨hm'.trans hm, vo, ha.trans ha', hl.trans hl', ?_⟩
  cases r with
  | Err e =>
    cases e with
    | Miss => exact ⟨by simp, by simp only [bindReply, hr.2]⟩
    | TooLarge => exact hr
    | Lexical _ | SyntaxError _ | Exhausted => simp only [bindReply, hr]
  | Ok p =>
    obtain ⟨v, rest, hw, hp, ht'⟩ := hr
    refine ⟨v, tr.append rest, by simp only [bindReply, hw], hp, ?_⟩
    rw [ht', ht, List.append_assoc]
    rfl

theorem Post.bind {A B C D : Type} {m : Computation A} {k : Outcome A × Parser → Computation C}
    {c : Bool} {last : A → Nat} {last' : C → Nat}
    {rel : Parser → A → B → Prop} {rel' : Parser → C → D → Prop}
    {s : Parser} {first : Reply B} {next : B → Nat → Reply D}
    (hm : m ⦃ r t => Post c last rel s r t first ⦄)
    (hprop : ∀ e t, k (.Err e, t) = ok (.Err e, t))
    (hok : ∀ a t v tr, t.mode = s.mode → t.log.Valid →
      s.arena.nodes.val <+: t.arena.nodes.val → first = .hit v (last a) tr → rel t a v →
      k (.Ok a, t) ⦃ r out => Post false last' rel' t r out (next v (last a)) ⦄) :
    Std.bind m k ⦃ r out => Post false last' rel' s r out (bindReply first next) ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, t⟩ ⟨hmode, hv, ha, hl, hr⟩
  cases r with
  | Err e =>
    rw [hprop, WP.spec_ok]
    refine ⟨hmode, hv, ha, hl, ?_⟩
    cases e <;> simp only [] at hr ⊢
    case Miss => simp [bindReply, hr.2]
    case TooLarge => exact hr
    all_goals simp [bindReply, hr]
  | Ok a =>
    obtain ⟨v, tr, he, hv', ht⟩ := hr
    apply WP.spec_mono (hok a t v tr hmode hv ha he hv')
    rintro ⟨r, out⟩ h
    rw [he]
    exact h.prepend (q := last a) hmode ha hl ht

end seedbed_typescript.parser
