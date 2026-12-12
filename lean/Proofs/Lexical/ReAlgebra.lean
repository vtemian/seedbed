import Proofs.Lexical.Re
import Proofs.Lexical.NumberModel

namespace Proofs.Lexical.Re

open Spec.Lexical Spec.Lexical.Re

structure Lang where
  mem : List Nat → Prop

namespace Lang

theorem ext {a b : Lang} (h : ∀ w, a.mem w ↔ b.mem w) : a = b := by
  cases a
  cases b
  congr
  funext w
  exact propext (h w)

instance : Add Lang := ⟨fun a b => ⟨fun w => a.mem w ∨ b.mem w⟩⟩

instance : Zero Lang := ⟨⟨fun _ => False⟩⟩

instance : One Lang := ⟨⟨fun w => w = []⟩⟩

instance : Mul Lang := ⟨fun a b => ⟨fun w => ∃ u v, w = u ++ v ∧ a.mem u ∧ b.mem v⟩⟩

def star (a : Lang) : Lang := ⟨fun w => ∃ ws : List (List Nat), w = ws.flatten ∧ ∀ u ∈ ws, a.mem u⟩

instance : AddCommMonoid Lang where
  add_assoc _ _ _ := ext fun _ => or_assoc
  zero_add _ := ext fun _ => ⟨fun h => h.elim False.elim id, Or.inr⟩
  add_zero _ := ext fun _ => ⟨fun h => h.elim id False.elim, Or.inl⟩
  add_comm _ _ := ext fun _ => or_comm
  nsmul := nsmulRec

theorem mul_assoc' (a b c : Lang) : a * b * c = a * (b * c) := by
  apply ext
  intro w
  constructor
  · rintro ⟨u, v, rfl, ⟨u1, u2, rfl, h1, h2⟩, h3⟩
    exact ⟨u1, u2 ++ v, by simp, h1, u2, v, rfl, h2, h3⟩
  · rintro ⟨u1, x, rfl, h1, ⟨u2, v, rfl, h2, h3⟩⟩
    exact ⟨u1 ++ u2, v, by simp, ⟨u1, u2, rfl, h1, h2⟩, h3⟩

theorem mul_add' (a b c : Lang) : a * (b + c) = a * b + a * c := by
  apply ext
  intro w
  constructor
  · rintro ⟨u, v, rfl, h1, h2 | h2⟩
    · exact Or.inl ⟨u, v, rfl, h1, h2⟩
    · exact Or.inr ⟨u, v, rfl, h1, h2⟩
  · rintro (⟨u, v, rfl, h1, h2⟩ | ⟨u, v, rfl, h1, h2⟩)
    · exact ⟨u, v, rfl, h1, Or.inl h2⟩
    · exact ⟨u, v, rfl, h1, Or.inr h2⟩

theorem add_mul' (a b c : Lang) : (a + b) * c = a * c + b * c := by
  apply ext
  intro w
  constructor
  · rintro ⟨u, v, rfl, h1 | h1, h2⟩
    · exact Or.inl ⟨u, v, rfl, h1, h2⟩
    · exact Or.inr ⟨u, v, rfl, h1, h2⟩
  · rintro (⟨u, v, rfl, h1, h2⟩ | ⟨u, v, rfl, h1, h2⟩)
    · exact ⟨u, v, rfl, Or.inl h1, h2⟩
    · exact ⟨u, v, rfl, Or.inr h1, h2⟩

theorem one_mul' (a : Lang) : 1 * a = a := by
  apply ext
  intro w
  constructor
  · rintro ⟨u, v, rfl, rfl, hv⟩
    exact hv
  · intro h
    exact ⟨[], w, rfl, rfl, h⟩

theorem mul_one' (a : Lang) : a * 1 = a := by
  apply ext
  intro w
  constructor
  · rintro ⟨u, v, rfl, hu, rfl⟩
    simpa using hu
  · intro h
    exact ⟨w, [], (List.append_nil w).symm, h, rfl⟩

theorem star_unfold (a : Lang) : star a = 1 + a * star a := by
  apply ext
  intro w
  constructor
  · rintro ⟨ws, rfl, h⟩
    cases ws with
    | nil => exact Or.inl rfl
    | cons u ws =>
      exact Or.inr ⟨u, ws.flatten, rfl, h u (by simp), ws, rfl, fun x hx => h x (by simp [hx])⟩
  · rintro (h | ⟨u, v, rfl, hu, ws, rfl, h⟩)
    · exact ⟨[], h, fun _ hx => nomatch hx⟩
    · refine ⟨u :: ws, rfl, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact hu
      · exact h x hx

end Lang

def den (r : Re) : Lang := ⟨fun w => r.accepts w = true⟩

theorem mem_den (r : Re) (w : List Nat) : (den r).mem w ↔ r.accepts w = true := Iff.rfl

theorem den_seq (a b : Re) : den (seq a b) = den a * den b := by
  apply Lang.ext
  intro w
  rw [mem_den, accepts_seq]
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨u, v, rfl, hu, hv⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨u, v, rfl, hu, hv⟩

theorem den_alt (a b : Re) : den (alt a b) = den a + den b := by
  apply Lang.ext
  intro w
  rw [mem_den, accepts_alt, Bool.or_eq_true]
  rfl

theorem den_empty : den empty = 1 := by
  apply Lang.ext
  intro w
  rw [mem_den, accepts_empty, List.isEmpty_iff]
  rfl

theorem den_star (a : Re) : den (star a) = Lang.star (den a) := by
  apply Lang.ext
  intro w
  rw [mem_den, accepts_star_iff]
  rfl

theorem den_opt (a : Re) : den (opt a) = 1 + den a := by
  rw [opt, den_alt, den_empty]

theorem accepts_of_den {a b : Re} (h : den a = den b) (v : List Nat) : a.accepts v = b.accepts v := by
  apply Bool.eq_iff_iff.2
  rw [← mem_den, ← mem_den, h]

theorem longest_of_den {a b : Re} (h : den a = den b) (w : List Nat) : a.longest w = b.longest w :=
  longest_of_equiv a b (accepts_of_den h) w

theorem den_lit_char (s : String) (ch : Char) (h : ascii s = [ch.toNat]) :
    den (lit s) = den (char (is ch)) := by
  apply Lang.ext
  intro w
  rw [mem_den, mem_den, accepts_lit, accepts_char, beq_iff_eq, h]
  constructor
  · rintro rfl
    exact ⟨ch.toNat, rfl, by simp [is]⟩
  · rintro ⟨c, rfl, hc⟩
    simp only [is, beq_iff_eq] at hc
    subst hc
    rfl

theorem den_char_or (p q : Nat → Bool) : den (alt (char p) (char q)) = den (char (fun x => p x || q x)) := by
  apply Lang.ext
  intro w
  rw [mem_den, mem_den, accepts_alt, Bool.or_eq_true, accepts_char, accepts_char, accepts_char]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩)
    · exact ⟨c, rfl, by simp [hc]⟩
    · exact ⟨c, rfl, by simp [hc]⟩
  · rintro ⟨c, rfl, hc⟩
    rcases Bool.or_eq_true_iff.1 hc with h | h
    · exact Or.inl ⟨c, rfl, h⟩
    · exact Or.inr ⟨c, rfl, h⟩

theorem nullable_of_den {a b : Re} (h : den a = den b) : a.nullable = b.nullable :=
  accepts_of_den h []

theorem accepts_seq_char_cons (q : Nat → Bool) (r : Re) (c : Nat) (v : List Nat) :
    (seq (char q) r).accepts (c :: v) = (q c && r.accepts v) := by
  rw [accepts_cons]
  simp only [deriv, nullable, Bool.false_eq_true, ↓reduceIte]
  cases hq : q c
  · simp only [Bool.false_eq_true, ↓reduceIte, accepts_seq_nothing, Bool.false_and]
  · simp only [↓reduceIte, accepts_seq_empty, Bool.true_and]

theorem longest_some_of_nullable (r : Re) (h : r.nullable = true) (w : List Nat) :
    r.longest w ≠ none := by
  intro hn
  have := (longest_eq_none r w).1 hn 0 (Nat.zero_le _)
  rw [List.take_zero, accepts_nil, h] at this
  cases this

theorem longest_cons_equiv (r r' : Re) (c : Nat) (w : List Nat)
    (h : ∀ v, r.accepts (c :: v) = r'.accepts v) :
    r.longest (c :: w) = match r'.longest w with
      | some n => some (n + 1)
      | none => if r.nullable then some 0 else none := by
  have he : (r.deriv c).longest w = r'.longest w := longest_of_equiv _ _ (fun v => h v) w
  cases hr : r'.longest w with
  | some n => exact longest_cons_of_some r c w n (he.trans hr)
  | none => exact longest_cons_of_none r c w (he.trans hr)

theorem longest_cons_dead (r : Re) (c : Nat) (w : List Nat) (h : ∀ v, r.accepts (c :: v) = false) :
    r.longest (c :: w) = if r.nullable then some 0 else none := by
  rw [longest_cons_equiv r nothing c w (fun v => (h v).trans (accepts_nothing v).symm),
    longest_of_dead nothing accepts_nothing w]

theorem longest_empty (w : List Nat) : empty.longest w = some 0 := by
  rw [longest_eq_some]
  refine ⟨Nat.zero_le _, rfl, ?_⟩
  intro m hm hml
  rw [accepts_empty]
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m =>
    cases w with
    | nil => exact absurd hml (Nat.not_succ_le_zero m)
    | cons c w => rfl

theorem not_nullable_of_none (r : Re) (w : List Nat) (h : r.longest w = none) : r.nullable = false := by
  cases hn : r.nullable
  · rfl
  · exact absurd h (longest_some_of_nullable r hn w)

def G (p : Nat → Bool) : Re := star (seq (opt (lit "_")) (char p))

theorem den_underscore : den (lit "_") = den (char (is '_')) := den_lit_char "_" '_' (by decide)

theorem den_seq_G (p : Nat → Bool) (b : Re) :
    den (seq (G p) b) = den (alt (alt b (seq (char p) (seq (G p) b)))
      (seq (char (is '_')) (seq (char p) (seq (G p) b)))) := by
  simp only [G, den_seq, den_star, den_opt, den_alt, den_underscore]
  conv_lhs => rw [Lang.star_unfold]
  simp only [Lang.add_mul', Lang.one_mul', Lang.mul_assoc', add_assoc]

theorem nullable_seq_G (p : Nat → Bool) (b : Re) : (seq (G p) b).nullable = b.nullable := by
  simp [G, nullable]

theorem accepts_seq_G (p : Nat → Bool) (b : Re) (c : Nat) (v : List Nat) :
    (seq (G p) b).accepts (c :: v) = (b.accepts (c :: v) || (p c && (seq (G p) b).accepts v) ||
      (is '_' c && (seq (char p) (seq (G p) b)).accepts v)) := by
  rw [accepts_of_den (den_seq_G p b), accepts_alt, accepts_alt, accepts_seq_char_cons,
    accepts_seq_char_cons]

theorem is_underscore (c : Nat) : is '_' c = (c == 95) := rfl

theorem accepts_seq_G_pos (p : Nat → Bool) (hp : p 95 = false) (b : Re)
    (hb : ∀ c v, (p c = true ∨ c = 95) → b.accepts (c :: v) = false) (c : Nat) (hc : p c = true)
    (v : List Nat) : (seq (G p) b).accepts (c :: v) = (seq (G p) b).accepts v := by
  have hne : c ≠ 95 := fun h => by rw [h, hp] at hc; cases hc
  rw [accepts_seq_G, hb c v (Or.inl hc), hc, is_underscore, beq_false_of_ne hne]
  simp

theorem accepts_seq_G_under (p : Nat → Bool) (hp : p 95 = false) (b : Re)
    (hb : ∀ c v, (p c = true ∨ c = 95) → b.accepts (c :: v) = false) (v : List Nat) :
    (seq (G p) b).accepts (95 :: v) = (seq (char p) (seq (G p) b)).accepts v := by
  rw [accepts_seq_G, hb 95 v (Or.inr rfl), hp]
  simp [is_underscore]

theorem accepts_seq_G_stop (p : Nat → Bool) (b : Re) (c : Nat) (hc : p c = false) (h95 : c ≠ 95)
    (v : List Nat) : (seq (G p) b).accepts (c :: v) = b.accepts (c :: v) := by
  rw [accepts_seq_G, hc, is_underscore, beq_false_of_ne h95]
  simp

theorem longest_seq_G_stop (p : Nat → Bool) (b : Re) (c : Nat) (hc : p c = false) (h95 : c ≠ 95)
    (w : List Nat) : (seq (G p) b).longest (c :: w) = b.longest (c :: w) := by
  apply longest_congr
  intro m _
  cases m with
  | zero => exact nullable_seq_G p b
  | succ m => exact accepts_seq_G_stop p b c hc h95 _

theorem longest_dead_head (b : Re) (c : Nat) (hb : ∀ v, b.accepts (c :: v) = false) (w : List Nat) :
    b.longest (c :: w) = if b.nullable then some 0 else none :=
  longest_cons_dead b c w hb

theorem longest_seq_G_under_stop (p : Nat → Bool) (hp : p 95 = false) (b : Re)
    (hb : ∀ c v, (p c = true ∨ c = 95) → b.accepts (c :: v) = false) (w : List Nat)
    (hw : (seq (char p) (seq (G p) b)).longest w = none) :
    (seq (G p) b).longest (95 :: w) = b.longest (95 :: w) := by
  rw [longest_cons_equiv _ _ 95 w (accepts_seq_G_under p hp b hb), hw, nullable_seq_G,
    longest_dead_head b 95 (fun v => hb 95 v (Or.inr rfl))]

theorem run_cons_pos (p : Nat → Bool) (c : Nat) (w : List Nat) (hc : p c = true) :
    Model.run p (c :: w) = Model.run p w + 1 := by
  cases w with
  | nil => simp [Model.run, hc]
  | cons d w => simp [Model.run, hc]

theorem run_cons_stop (p : Nat → Bool) (c : Nat) (w : List Nat) (hc : p c = false) (h95 : c ≠ 95) :
    Model.run p (c :: w) = 0 := by
  cases w with
  | nil => simp [Model.run, hc]
  | cons d w => simp [Model.run, hc, is_underscore, h95]

theorem longest_seq_run (p : Nat → Bool) (hp : p 95 = false) (b : Re)
    (hb : ∀ c v, (p c = true ∨ c = 95) → b.accepts (c :: v) = false) :
    ∀ w, (seq (G p) b).longest w = (b.longest (w.drop (Model.run p w))).map (Model.run p w + ·)
  | [] => by
    show (seq (G p) b).longest [] = (b.longest []).map (0 + ·)
    rw [longest_nil, longest_nil, nullable_seq_G]
    cases b.nullable <;> rfl
  | [c] => by
    by_cases hc : p c = true
    · have h0 : Model.run p [] = 0 := rfl
      rw [run_cons_pos p c [] hc, longest_cons_equiv _ _ c [] (accepts_seq_G_pos p hp b hb c hc), h0,
        Nat.zero_add, List.drop_one, List.tail_cons, longest_nil, longest_nil, nullable_seq_G]
      cases b.nullable <;> rfl
    · have hc' : p c = false := by simpa using hc
      by_cases h95 : c = 95
      · subst h95
        rw [longest_seq_G_under_stop p hp b hb [] (longest_seq_char_nil p _)]
        simp [Model.run, hp]
      · rw [longest_seq_G_stop p b c hc' h95, run_cons_stop p c [] hc' h95]
        simp
  | c :: d :: w => by
    by_cases hc : p c = true
    · have ih := longest_seq_run p hp b hb (d :: w)
      rw [run_cons_pos p c (d :: w) hc,
        longest_cons_equiv _ _ c (d :: w) (accepts_seq_G_pos p hp b hb c hc), ih,
        List.drop_succ_cons]
      cases hl : b.longest ((d :: w).drop (Model.run p (d :: w))) with
      | some n =>
        simp only [Option.map_some]
        rw [Nat.add_right_comm]
      | none =>
        simp only [Option.map_none, nullable_seq_G, not_nullable_of_none b _ hl]
        rfl
    · have hc' : p c = false := by simpa using hc
      by_cases h95 : c = 95
      · subst h95
        by_cases hd : p d = true
        · have ih := longest_seq_run p hp b hb w
          have hrun : Model.run p (95 :: d :: w) = Model.run p w + 2 := by
            simp [Model.run, hp, is_underscore, hd]
          rw [hrun, longest_cons_equiv _ _ 95 (d :: w) (accepts_seq_G_under p hp b hb),
            longest_seq_char_cons]
          simp only [hd, ↓reduceIte]
          rw [ih]
          simp only [List.drop_succ_cons]
          cases hl : b.longest (w.drop (Model.run p w)) with
          | some n =>
            simp only [Option.map_some]
            exact congrArg some (by scalar_tac)
          | none =>
            simp only [Option.map_none, nullable_seq_G, not_nullable_of_none b _ hl]
            rfl
        · have hd' : p d = false := by simpa using hd
          have hw : (seq (char p) (seq (G p) b)).longest (d :: w) = none := by
            rw [longest_seq_char_cons, hd']
            rfl
          rw [longest_seq_G_under_stop p hp b hb (d :: w) hw]
          simp [Model.run, hp, is_underscore, hd']
      · rw [longest_seq_G_stop p b c hc' h95, run_cons_stop p c (d :: w) hc' h95]
        simp

theorem longest_G (p : Nat → Bool) (hp : p 95 = false) (w : List Nat) :
    (G p).longest w = some (Model.run p w) := by
  have h : den (seq (G p) empty) = den (G p) := by rw [den_seq, den_empty, Lang.mul_one']
  rw [← longest_of_den h, longest_seq_run p hp empty (fun c v _ => accepts_empty (c :: v)),
    longest_empty]
  rfl
