import Aeneas
import Spec.Lexical.Notation

namespace Spec.Lexical.Re

theorem accepts_nil (r : Re) : r.accepts [] = r.nullable := rfl

theorem accepts_cons (r : Re) (c : Nat) (w : List Nat) :
    r.accepts (c :: w) = (r.deriv c).accepts w := rfl

theorem accepts_append (r : Re) (u v : List Nat) :
    r.accepts (u ++ v) = (u.foldl (fun r c => r.deriv c) r).accepts v := by
  simp [accepts, List.foldl_append]

theorem accepts_nothing (w : List Nat) : nothing.accepts w = false := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

theorem accepts_empty (w : List Nat) : empty.accepts w = w.isEmpty := by
  cases w with
  | nil => rfl
  | cons c w => exact accepts_nothing w

theorem accepts_char (p : Nat → Bool) (w : List Nat) :
    (char p).accepts w = true ↔ ∃ c, w = [c] ∧ p c = true := by
  cases w with
  | nil => simp [accepts, nullable]
  | cons c w =>
    rw [accepts_cons]
    simp only [deriv]
    split
    · next h =>
      rw [accepts_empty]
      simp [h]
    · next h =>
      rw [accepts_nothing]
      simp [h]

theorem accepts_char_single (p : Nat → Bool) (c : Nat) : (char p).accepts [c] = p c := by
  rw [accepts_cons]
  simp only [deriv]
  split
  · next h => rw [h]; rfl
  · next h => simp [h, accepts_nothing]

theorem accepts_alt (a b : Re) (w : List Nat) :
    (alt a b).accepts w = (a.accepts w || b.accepts w) := by
  induction w generalizing a b with
  | nil => rfl
  | cons c w ih => exact ih (a.deriv c) (b.deriv c)

theorem accepts_seq (a b : Re) (w : List Nat) :
    (seq a b).accepts w = true ↔
      ∃ u v, w = u ++ v ∧ a.accepts u = true ∧ b.accepts v = true := by
  induction w generalizing a with
  | nil => simp [accepts, nullable]
  | cons c w ih =>
    rw [accepts_cons]
    simp only [deriv]
    split
    · next hn =>
      rw [accepts_alt, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨u, v, rfl, hu, hv⟩ | hb)
        · exact ⟨c :: u, v, rfl, hu, hv⟩
        · exact ⟨[], c :: w, rfl, hn, hb⟩
      · rintro ⟨u, v, huv, hu, hv⟩
        cases u with
        | nil =>
          right
          simp only [List.nil_append] at huv
          rw [← huv] at hv
          exact hv
        | cons d u =>
          left
          simp only [List.cons_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl⟩ := huv
          exact ⟨u, v, rfl, hu, hv⟩
    · next hn =>
      rw [ih]
      constructor
      · rintro ⟨u, v, rfl, hu, hv⟩
        exact ⟨c :: u, v, rfl, hu, hv⟩
      · rintro ⟨u, v, huv, hu, hv⟩
        cases u with
        | nil => exact absurd hu (by rw [accepts_nil]; exact hn)
        | cons d u =>
          simp only [List.cons_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl⟩ := huv
          exact ⟨u, v, rfl, hu, hv⟩

theorem accepts_seq_empty (r : Re) (w : List Nat) : (seq empty r).accepts w = r.accepts w := by
  apply Bool.eq_iff_iff.2
  rw [accepts_seq]
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    rw [accepts_empty, List.isEmpty_iff] at hu
    subst hu
    exact hv
  · intro h
    exact ⟨[], w, rfl, rfl, h⟩

theorem accepts_seq_nothing (r : Re) (w : List Nat) : (seq nothing r).accepts w = false := by
  apply Bool.eq_false_iff.2
  rw [ne_eq, accepts_seq]
  rintro ⟨u, v, _, hu, _⟩
  rw [accepts_nothing] at hu
  cases hu

theorem accepts_star_unfold (a : Re) (w : List Nat) :
    (star a).accepts w = true ↔
      w = [] ∨ ∃ u v, u ≠ [] ∧ w = u ++ v ∧ a.accepts u = true ∧ (star a).accepts v = true := by
  cases w with
  | nil => simp [accepts, nullable]
  | cons c w =>
    rw [accepts_cons]
    simp only [deriv]
    rw [accepts_seq]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact Or.inr ⟨c :: u, v, by simp, rfl, hu, hv⟩
    · rintro (h | ⟨u, v, hne, huv, hu, hv⟩)
      · cases h
      · cases u with
        | nil => exact absurd rfl hne
        | cons d u =>
          simp only [List.cons_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl⟩ := huv
          exact ⟨u, v, rfl, hu, hv⟩

theorem accepts_star_flatten (a : Re) (ws : List (List Nat)) (h : ∀ u ∈ ws, a.accepts u = true) :
    (star a).accepts ws.flatten = true := by
  induction ws with
  | nil => rfl
  | cons u ws ih =>
    rw [List.flatten_cons]
    have hu := h u (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    cases u with
    | nil => simpa using hrest
    | cons c u =>
      rw [accepts_star_unfold]
      exact Or.inr ⟨c :: u, ws.flatten, by simp, rfl, hu, hrest⟩

theorem flatten_of_accepts_star (a : Re) :
    ∀ (n : Nat) (w : List Nat), w.length ≤ n → (star a).accepts w = true →
      ∃ ws : List (List Nat), w = ws.flatten ∧ ∀ u ∈ ws, u ≠ [] ∧ a.accepts u = true
  | 0, w, hl, _ => ⟨[], by simpa using hl, by simp⟩
  | n + 1, w, hl, h => by
    rcases (accepts_star_unfold a w).1 h with rfl | ⟨u, v, hne, rfl, hu, hv⟩
    · exact ⟨[], rfl, by simp⟩
    · have hpos := List.length_pos_iff.2 hne
      have hv' : v.length ≤ n := by
        simp only [List.length_append] at hl
        scalar_tac
      obtain ⟨ws, hws, hall⟩ := flatten_of_accepts_star a n v hv' hv
      refine ⟨u :: ws, by simp [hws], ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hne, hu⟩
      · exact hall x hx

theorem accepts_star (a : Re) (w : List Nat) :
    (star a).accepts w = true ↔
      ∃ ws : List (List Nat), w = ws.flatten ∧ ∀ u ∈ ws, u ≠ [] ∧ a.accepts u = true := by
  constructor
  · exact flatten_of_accepts_star a w.length w (Nat.le_refl _)
  · rintro ⟨ws, rfl, h⟩
    exact accepts_star_flatten a ws (fun u hu => (h u hu).2)

theorem accepts_star_iff (a : Re) (w : List Nat) :
    (star a).accepts w = true ↔
      ∃ ws : List (List Nat), w = ws.flatten ∧ ∀ u ∈ ws, a.accepts u = true := by
  constructor
  · intro h
    obtain ⟨ws, hw, hall⟩ := (accepts_star a w).1 h
    exact ⟨ws, hw, fun u hu => (hall u hu).2⟩
  · rintro ⟨ws, rfl, h⟩
    exact accepts_star_flatten a ws h

theorem accepts_opt (a : Re) (w : List Nat) : (opt a).accepts w = (w.isEmpty || a.accepts w) := by
  rw [opt, accepts_alt, accepts_empty]

theorem accepts_plus (a : Re) (w : List Nat) :
    (plus a).accepts w = true ↔
      ∃ ws : List (List Nat), ws ≠ [] ∧ w = ws.flatten ∧ ∀ u ∈ ws, a.accepts u = true := by
  rw [plus, accepts_seq]
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    obtain ⟨ws, rfl, hall⟩ := (accepts_star_iff a v).1 hv
    refine ⟨u :: ws, by simp, by simp, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hu
    · exact hall x hx
  · rintro ⟨ws, hne, rfl, hall⟩
    cases ws with
    | nil => exact absurd rfl hne
    | cons u ws =>
      refine ⟨u, ws.flatten, by simp, hall u (by simp), ?_⟩
      exact accepts_star_flatten a ws (fun x hx => hall x (by simp [hx]))

theorem accepts_seqs (rs : List Re) (w : List Nat) :
    (seqs rs).accepts w = true ↔
      ∃ ws : List (List Nat), w = ws.flatten ∧ List.Forall₂ (fun r u => r.accepts u = true) rs ws := by
  induction rs generalizing w with
  | nil =>
    rw [show seqs [] = empty from rfl, accepts_empty, List.isEmpty_iff]
    constructor
    · rintro rfl
      exact ⟨[], rfl, List.Forall₂.nil⟩
    · rintro ⟨ws, rfl, h⟩
      cases h
      rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [show seqs [a] = a from rfl]
      constructor
      · intro h
        exact ⟨[w], by simp, List.Forall₂.cons h List.Forall₂.nil⟩
      · rintro ⟨ws, rfl, h⟩
        cases h with
        | cons h1 h2 =>
          cases h2
          simpa using h1
    | cons b rest =>
      rw [show seqs (a :: b :: rest) = seq a (seqs (b :: rest)) from rfl, accepts_seq]
      constructor
      · rintro ⟨u, v, rfl, hu, hv⟩
        obtain ⟨ws, rfl, hws⟩ := (ih v).1 hv
        exact ⟨u :: ws, by simp, List.Forall₂.cons hu hws⟩
      · rintro ⟨ws, rfl, h⟩
        cases h with
        | cons hu hws => exact ⟨_, _, by simp, hu, (ih _).2 ⟨_, rfl, hws⟩⟩

theorem accepts_alts (rs : List Re) (w : List Nat) :
    (alts rs).accepts w = rs.any (fun r => r.accepts w) := by
  induction rs with
  | nil => exact accepts_nothing w
  | cons a rest ih =>
    cases rest with
    | nil => simp [alts]
    | cons b rest =>
      rw [show alts (a :: b :: rest) = alt a (alts (b :: rest)) from rfl, accepts_alt, ih]
      simp

theorem accepts_range (lo hi : Char) (w : List Nat) :
    (range lo hi).accepts w = true ↔ ∃ c, w = [c] ∧ between lo hi c = true :=
  accepts_char _ w

theorem accepts_seqs_chars (l : List Char) (w : List Nat) :
    (seqs (l.map fun ch => char (is ch))).accepts w = true ↔ w = l.map Char.toNat := by
  induction l generalizing w with
  | nil =>
    rw [List.map_nil, show seqs [] = empty from rfl, accepts_empty, List.isEmpty_iff]
    rfl
  | cons ch rest ih =>
    cases rest with
    | nil =>
      rw [List.map_cons, List.map_nil, show ∀ r : Re, seqs [r] = r from fun _ => rfl,
        accepts_char]
      simp [is]
    | cons d rest =>
      simp only [List.map_cons] at ih ⊢
      rw [show ∀ (a b : Re) (rs : List Re), seqs (a :: b :: rs) = seq a (seqs (b :: rs)) from
          fun _ _ _ => rfl, accepts_seq]
      constructor
      · rintro ⟨u, v, rfl, hu, hv⟩
        obtain ⟨c, rfl, hc⟩ := (accepts_char _ u).1 hu
        rw [(ih v).1 hv]
        simp only [is, beq_iff_eq] at hc
        simp [hc]
      · intro h
        refine ⟨[ch.toNat], (d :: rest).map Char.toNat, by simp [h], ?_, (ih _).2 rfl⟩
        rw [accepts_char_single]
        simp [is]

theorem accepts_lit (text : String) (w : List Nat) : (lit text).accepts w = (w == ascii text) := by
  apply Bool.eq_iff_iff.2
  rw [lit, accepts_seqs_chars, beq_iff_eq]
  rfl

theorem longest_nil (r : Re) : r.longest [] = if r.nullable then some 0 else none := rfl

theorem longest_cons_of_some (r : Re) (c : Nat) (w : List Nat) (n : Nat)
    (h : (r.deriv c).longest w = some n) : r.longest (c :: w) = some (n + 1) := by
  simp only [longest, h]

theorem longest_cons_of_none (r : Re) (c : Nat) (w : List Nat)
    (h : (r.deriv c).longest w = none) :
    r.longest (c :: w) = if r.nullable then some 0 else none := by
  simp only [longest, h]

theorem longest_spec (r : Re) (w : List Nat) :
    (∀ n, r.longest w = some n → n ≤ w.length ∧ r.accepts (w.take n) = true ∧
      ∀ m, n < m → m ≤ w.length → r.accepts (w.take m) = false) ∧
    (r.longest w = none → ∀ m, m ≤ w.length → r.accepts (w.take m) = false) := by
  induction w generalizing r with
  | nil =>
    rw [longest_nil]
    split
    · next h =>
      refine ⟨?_, fun hn => nomatch hn⟩
      intro n hn
      cases hn
      exact ⟨Nat.le_refl 0, h, fun m hm hml => absurd (Nat.lt_of_lt_of_le hm hml) (Nat.lt_irrefl 0)⟩
    · next h =>
      refine ⟨(fun n hn => nomatch hn), ?_⟩
      intro _ m hm
      rw [Nat.le_zero.1 hm]
      simpa [accepts] using h
  | cons c w ih =>
    obtain ⟨ih1, ih2⟩ := ih (r.deriv c)
    cases hk : (r.deriv c).longest w with
    | some k =>
      rw [longest_cons_of_some r c w k hk]
      obtain ⟨hk1, hk2, hk3⟩ := ih1 k hk
      refine ⟨?_, fun h => nomatch h⟩
      intro n hn
      cases hn
      refine ⟨by simpa using hk1, hk2, ?_⟩
      intro m hm hml
      cases m with
      | zero => exact absurd hm (Nat.not_lt_zero _)
      | succ m => exact hk3 m (Nat.lt_of_succ_lt_succ hm) (by simpa using hml)
    | none =>
      rw [longest_cons_of_none r c w hk]
      have h2 := ih2 hk
      split
      · next hn =>
        refine ⟨?_, fun h => nomatch h⟩
        intro n h
        cases h
        refine ⟨Nat.zero_le _, by simpa [accepts] using hn, ?_⟩
        intro m hm hml
        cases m with
        | zero => exact absurd hm (Nat.lt_irrefl 0)
        | succ m => exact h2 m (by simpa using hml)
      · next hn =>
        refine ⟨(fun n h => nomatch h), ?_⟩
        intro _ m hml
        cases m with
        | zero => simpa [accepts] using hn
        | succ m => exact h2 m (by simpa using hml)

theorem longest_eq_some (r : Re) (w : List Nat) (n : Nat) :
    r.longest w = some n ↔ n ≤ w.length ∧ r.accepts (w.take n) = true ∧
      ∀ m, n < m → m ≤ w.length → r.accepts (w.take m) = false := by
  constructor
  · exact (longest_spec r w).1 n
  · rintro ⟨h1, h2, h3⟩
    cases hl : r.longest w with
    | none =>
      have := (longest_spec r w).2 hl n h1
      rw [h2] at this
      cases this
    | some k =>
      obtain ⟨hk1, hk2, hk3⟩ := (longest_spec r w).1 k hl
      rcases Nat.lt_trichotomy k n with hlt | heq | hgt
      · rw [hk3 n hlt h1] at h2
        cases h2
      · rw [heq]
      · rw [h3 k hgt hk1] at hk2
        cases hk2

theorem longest_eq_none (r : Re) (w : List Nat) :
    r.longest w = none ↔ ∀ m, m ≤ w.length → r.accepts (w.take m) = false := by
  constructor
  · exact (longest_spec r w).2
  · intro h
    cases hl : r.longest w with
    | none => rfl
    | some k =>
      obtain ⟨hk1, hk2, _⟩ := (longest_spec r w).1 k hl
      rw [h k hk1] at hk2
      cases hk2

theorem longest_le_length (r : Re) (w : List Nat) (n : Nat) (h : r.longest w = some n) :
    n ≤ w.length :=
  ((longest_eq_some r w n).1 h).1

theorem longest_congr (a b : Re) (w : List Nat)
    (h : ∀ m, m ≤ w.length → a.accepts (w.take m) = b.accepts (w.take m)) :
    a.longest w = b.longest w := by
  cases ha : a.longest w with
  | none =>
    symm
    rw [longest_eq_none]
    intro m hm
    rw [← h m hm]
    exact (longest_eq_none a w).1 ha m hm
  | some n =>
    symm
    obtain ⟨h1, h2, h3⟩ := (longest_eq_some a w n).1 ha
    rw [longest_eq_some]
    refine ⟨h1, by rw [← h n h1]; exact h2, ?_⟩
    intro m hm hml
    rw [← h m hml]
    exact h3 m hm hml

theorem longest_of_equiv (a b : Re) (h : ∀ v, a.accepts v = b.accepts v) (w : List Nat) :
    a.longest w = b.longest w :=
  longest_congr a b w (fun m _ => h (w.take m))

theorem longest_of_dead (r : Re) (h : ∀ v, r.accepts v = false) (w : List Nat) :
    r.longest w = none :=
  (longest_eq_none r w).2 (fun m _ => h (w.take m))

theorem longest_alt (a b : Re) (w : List Nat) :
    (alt a b).longest w =
      match a.longest w, b.longest w with
      | some x, some y => some (max x y)
      | some x, none => some x
      | none, y => y := by
  have hacc : ∀ v, (alt a b).accepts v = (a.accepts v || b.accepts v) := accepts_alt a b
  cases ha : a.longest w with
  | none =>
    have hna := (longest_eq_none a w).1 ha
    cases hb : b.longest w with
    | none =>
      rw [longest_eq_none]
      intro m hm
      rw [hacc, hna m hm, (longest_eq_none b w).1 hb m hm]
      rfl
    | some y =>
      obtain ⟨y1, y2, y3⟩ := (longest_eq_some b w y).1 hb
      rw [longest_eq_some]
      refine ⟨y1, by rw [hacc, y2]; simp, ?_⟩
      intro m hm hml
      rw [hacc, hna m hml, y3 m hm hml]
      rfl
  | some x =>
    obtain ⟨x1, x2, x3⟩ := (longest_eq_some a w x).1 ha
    cases hb : b.longest w with
    | none =>
      have hnb := (longest_eq_none b w).1 hb
      rw [longest_eq_some]
      refine ⟨x1, by rw [hacc, x2]; simp, ?_⟩
      intro m hm hml
      rw [hacc, hnb m hml, x3 m hm hml]
      rfl
    | some y =>
      obtain ⟨y1, y2, y3⟩ := (longest_eq_some b w y).1 hb
      rw [longest_eq_some]
      refine ⟨Nat.max_le.2 ⟨x1, y1⟩, ?_, ?_⟩
      · rw [hacc]
        rcases Nat.le_total x y with hxy | hxy
        · rw [Nat.max_eq_right hxy, y2]
          simp
        · rw [Nat.max_eq_left hxy, x2]
          simp
      · intro m hm hml
        rw [hacc, x3 m (Nat.lt_of_le_of_lt (Nat.le_max_left x y) hm) hml,
          y3 m (Nat.lt_of_le_of_lt (Nat.le_max_right x y) hm) hml]
        rfl

theorem longest_star_char (p : Nat → Bool) (w : List Nat) :
    (star (char p)).longest w = some (w.takeWhile p).length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : p c = true
    · have hd : ((star (char p)).deriv c).longest w = some (w.takeWhile p).length := by
        rw [← ih]
        apply longest_of_equiv
        intro v
        simp only [deriv, hc, ↓reduceIte]
        exact accepts_seq_empty _ v
      rw [longest_cons_of_some _ c w _ hd, List.takeWhile_cons_of_pos hc, List.length_cons]
    · have hd : ((star (char p)).deriv c).longest w = none := by
        apply longest_of_dead
        intro v
        simp only [deriv, hc]
        exact accepts_seq_nothing _ v
      rw [longest_cons_of_none _ c w hd, List.takeWhile_cons_of_neg hc]
      rfl

theorem longest_seq_char_nil (p : Nat → Bool) (r : Re) : (seq (char p) r).longest [] = none := rfl

theorem longest_seq_char_cons (p : Nat → Bool) (r : Re) (c : Nat) (w : List Nat) :
    (seq (char p) r).longest (c :: w) = if p c then (r.longest w).map (· + 1) else none := by
  by_cases hc : p c = true
  · have hd : ((seq (char p) r).deriv c).longest w = r.longest w := by
      apply longest_of_equiv
      intro v
      simp only [deriv, nullable, Bool.false_eq_true, hc, ↓reduceIte]
      exact accepts_seq_empty _ v
    simp only [hc, ↓reduceIte]
    cases hr : r.longest w with
    | some k =>
      rw [hr] at hd
      exact longest_cons_of_some _ c w k hd
    | none =>
      rw [hr] at hd
      rw [longest_cons_of_none _ c w hd]
      rfl
  · have hd : ((seq (char p) r).deriv c).longest w = none := by
      apply longest_of_dead
      intro v
      simp only [deriv, nullable, Bool.false_eq_true, hc, ↓reduceIte]
      exact accepts_seq_nothing _ v
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [longest_cons_of_none _ c w hd]
    rfl

end Spec.Lexical.Re
