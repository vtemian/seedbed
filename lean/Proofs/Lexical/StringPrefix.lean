import Proofs.Lexical.StringTriple
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Strings

open Spec.Lexical

def letter_bit (b : Nat) : Nat :=
  if b = 98 ∨ b = 66 then 1 else if b = 114 ∨ b = 82 then 2 else if b = 117 ∨ b = 85 then 4
  else if b = 102 ∨ b = 70 then 8 else if b = 116 ∨ b = 84 then 16 else 0

def prefix_bits : List Nat → Nat
  | [] => 0
  | b :: p => letter_bit b ||| prefix_bits p

def run (q : List Nat) : List Nat → List Nat
  | [] => []
  | b :: w => if distinct_prefix_letters (q ++ [b]) then b :: run (q ++ [b]) w else []

def letters : List Nat := [98, 66, 114, 82, 117, 85, 102, 70, 116, 84]

theorem prefix_letter_iff (x : Nat) : prefix_letter x = true ↔ x ∈ letters := by
  have hl : "bBrRuUfFtT".toList = ['b', 'B', 'r', 'R', 'u', 'U', 'f', 'F', 't', 'T'] := by decide
  simp [prefix_letter, oneOf, hl, is, letters]

theorem letter_bit_zero (x : Nat) (h : x ∉ letters) : letter_bit x = 0 := by
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp [letter_bit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem letter_bit_pos : ∀ x ∈ letters, letter_bit x ≠ 0 := by decide

theorem letter_lower : ∀ x ∈ letters, lower x ∈ [98, 114, 117, 102, 116] := by decide

theorem key_bits : ∀ B, B < 32 → ∀ x ∈ letters, ∀ y ∈ letters,
    ((letter_bit x ||| B) &&& letter_bit y ≠ 0 ↔ (lower x = lower y ∨ B &&& letter_bit y ≠ 0)) := by
  decide +kernel

theorem bits_step : ∀ B, B < 32 → ∀ x ∈ letters, (letter_bit x ||| B) < 32 := by decide +kernel

theorem bits_lt (q : List Nat) (h : ∀ x ∈ q, x ∈ letters) : prefix_bits q < 32 := by
  induction q with
  | nil => decide
  | cons x q ih =>
    exact bits_step _ (ih fun y hy => h y (List.mem_cons_of_mem x hy)) x (h x List.mem_cons_self)

theorem seen_iff (q : List Nat) (hq : ∀ x ∈ q, x ∈ letters) (y : Nat) (hy : y ∈ letters) :
    prefix_bits q &&& letter_bit y ≠ 0 ↔ lower y ∈ q.map lower := by
  induction q with
  | nil => simp [prefix_bits]
  | cons x q ih =>
    have hq' : ∀ z ∈ q, z ∈ letters := fun z hz => hq z (List.mem_cons_of_mem x hz)
    rw [prefix_bits, key_bits _ (bits_lt q hq') x (hq x List.mem_cons_self) y hy, ih hq',
      List.map_cons, List.mem_cons, eq_comm]

theorem bits_snoc (q : List Nat) (b : Nat) :
    prefix_bits (q ++ [b]) = prefix_bits q ||| letter_bit b := by
  induction q with
  | nil => simp [prefix_bits]
  | cons x q ih => rw [List.cons_append, prefix_bits, prefix_bits, ih, Nat.lor_assoc]

theorem dpl_iff (p : List Nat) :
    distinct_prefix_letters p = true ↔ (∀ x ∈ p, x ∈ letters) ∧ (p.map lower).Nodup := by
  simp [distinct_prefix_letters, prefix_letter_iff]

theorem dpl_snoc (q : List Nat) (b : Nat) (hq : distinct_prefix_letters q = true) :
    distinct_prefix_letters (q ++ [b]) = true ↔ b ∈ letters ∧ lower b ∉ q.map lower := by
  rw [dpl_iff] at hq ⊢
  simp only [List.mem_append, List.mem_singleton, List.map_append, List.map_cons, List.map_nil,
    List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_self, true_and, hq.2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 b (Or.inr rfl), fun hm => ?_⟩
    exact h2 _ hm _ rfl rfl
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun a ha c hc hac => ?_⟩
    · rcases hx with hx | rfl
      · exact hq.1 x hx
      · exact h1
    · subst hc
      subst hac
      exact h2 ha

theorem dpl_append_left (u v : List Nat) (h : distinct_prefix_letters (u ++ v) = true) :
    distinct_prefix_letters u = true := by
  rw [dpl_iff] at h ⊢
  rw [List.map_append] at h
  exact ⟨fun x hx => h.1 x (List.mem_append_left v hx), (List.nodup_append.1 h.2).1⟩

theorem dpl_take (w : List Nat) (m m' : Nat) (hm : m ≤ m') (h : distinct_prefix_letters (w.take m') = true) :
    distinct_prefix_letters (w.take m) = true := by
  have e : (w.take m').take m = w.take m := by rw [List.take_take, Nat.min_eq_left hm]
  rw [← e]
  apply dpl_append_left _ ((w.take m').drop m)
  rw [List.take_append_drop]
  exact h

theorem dpl_le (p : List Nat) (h : distinct_prefix_letters p = true) : p.length ≤ 5 := by
  rw [dpl_iff] at h
  have hs : (p.map lower).Subperm [98, 114, 117, 102, 116] := h.2.subperm (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact letter_lower x (h.1 x hx))
  have := hs.length_le
  simpa using this

theorem run_spec (w : List Nat) : ∀ q : List Nat, distinct_prefix_letters q = true →
    w.take (run q w).length = run q w ∧ distinct_prefix_letters (q ++ run q w) = true ∧
      ((run q w).length < w.length → distinct_prefix_letters (q ++ w.take ((run q w).length + 1)) = false) := by
  induction w with
  | nil => intro q hq; simp [run, hq]
  | cons b w ih =>
    intro q hq
    by_cases h : distinct_prefix_letters (q ++ [b]) = true
    · obtain ⟨h1, h2, h3⟩ := ih (q ++ [b]) h
      simp only [run, h, ↓reduceIte, List.length_cons, List.take_succ_cons, h1, true_and]
      refine ⟨?_, fun hl => ?_⟩
      · rw [← List.singleton_append, ← List.append_assoc]
        exact h2
      · rw [← List.singleton_append, ← List.append_assoc]
        exact h3 (by simpa using hl)
    · simp only [run, h, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.take_zero,
        List.append_nil, hq, true_and, Nat.zero_add, List.take_succ_cons]
      exact fun _ => trivial

theorem filter_range_last (P : Nat → Bool) (k : Nat) : ∀ n, k ≤ n → (∀ m ≤ n, P m = decide (m ≤ k)) →
    ((List.range (n + 1)).filter P).getLast? = some k
  | 0, hk, hP => by
    have hk0 : k = 0 := Nat.le_zero.1 hk
    subst hk0
    have := hP 0 (Nat.le_refl 0)
    simp [List.range_succ, this]
  | n + 1, hk, hP => by
    rw [List.range_succ, List.filter_append]
    by_cases hkn : k = n + 1
    · subst hkn
      have := hP (n + 1) (Nat.le_refl _)
      simp [this]
    · have hk' : k ≤ n := by scalar_tac
      have hPn : P (n + 1) = false := by rw [hP (n + 1) (Nat.le_refl _)]; simp; scalar_tac
      simp only [List.filter_cons, hPn, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil]
      exact filter_range_last P k n hk' (fun m hm => hP m (Nat.le_succ_of_le hm))

theorem string_prefix_run (w : List Nat) : string_prefix w = run [] w := by
  obtain ⟨h1, h2, h3⟩ := run_spec w [] rfl
  rw [List.nil_append] at h2
  simp only [List.nil_append] at h3
  have hk5 := dpl_le _ h2
  have hdk : distinct_prefix_letters (w.take (run [] w).length) = true := by rw [h1]; exact h2
  by_cases hw : (run [] w).length < w.length
  · have hP : ∀ m ≤ 5, distinct_prefix_letters (w.take m) = decide (m ≤ (run [] w).length) := by
      intro m _
      by_cases hm : m ≤ (run [] w).length
      · rw [dpl_take w m _ hm hdk]
        simp [hm]
      · have hf := h3 hw
        cases hc : distinct_prefix_letters (w.take m)
        · simp [hm]
        · rw [dpl_take w _ m (by scalar_tac) hc] at hf
          cases hf
    have e := filter_range_last (fun m => distinct_prefix_letters (w.take m)) _ 5 hk5 hP
    simp only [string_prefix, List.filter_map, List.getLast?_map, Function.comp_def]
    simp only [Nat.reduceAdd] at e
    rw [e]
    simpa using h1
  · have hlen : w.length ≤ (run [] w).length := Nat.le_of_not_lt hw
    have hP : ∀ m ≤ 5, distinct_prefix_letters (w.take m) = decide (m ≤ 5) := by
      intro m hm
      by_cases hmk : m ≤ (run [] w).length
      · rw [dpl_take w m _ hmk hdk]
        simp [hm]
      · rw [List.take_of_length_le (by scalar_tac), ← List.take_of_length_le hlen, hdk]
        simp [hm]
    have e := filter_range_last (fun m => distinct_prefix_letters (w.take m)) 5 5 (Nat.le_refl 5) hP
    simp only [string_prefix, List.filter_map, List.getLast?_map, Function.comp_def]
    simp only [Nat.reduceAdd] at e
    rw [e]
    simp only [Option.map_some, Option.getD_some]
    rw [List.take_of_length_le (by scalar_tac), ← h1, List.take_of_length_le hlen]

theorem string_prefix_dpl (w : List Nat) : distinct_prefix_letters (string_prefix w) = true := by
  rw [string_prefix_run]
  have := (run_spec w [] rfl).2.1
  rwa [List.nil_append] at this

end Proofs.Lexical.Strings

namespace seedbed_python.lexer.string

open parser Proofs.Lexical.Strings Spec.Lexical

theorem prefix_letter_eq (byte : U8) : prefix_letter byte ⦃ l => l.val = letter_bit byte.val ⦄ := by
  unfold prefix_letter
  split
  case h_11 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    have n1 : byte.val ≠ 98 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n2 : byte.val ≠ 66 := fun h => h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n3 : byte.val ≠ 114 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n4 : byte.val ≠ 82 := fun h => h4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n5 : byte.val ≠ 117 := fun h => h5 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n6 : byte.val ≠ 85 := fun h => h6 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n7 : byte.val ≠ 102 := fun h => h7 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n8 : byte.val ≠ 70 := fun h => h8 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n9 : byte.val ≠ 116 := fun h => h9 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n10 : byte.val ≠ 84 := fun h => h10 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp [letter_bit, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10]
  all_goals (simp only [WP.spec_ok]; decide +kernel)

theorem scan_prefix_loop_eq (source : Slice U8) (pos : Usize) (seen : U8) (q : List Nat)
    (hq : distinct_prefix_letters q = true) (hs : seen.val = prefix_bits q) :
    scan_prefix_loop source pos seen ⦃ r => r.1.val = pos.val + (run q ((specSrc source).drop pos.val)).length ∧
      r.2.val = prefix_bits (q ++ run q ((specSrc source).drop pos.val)) ⦄ := by
  unfold scan_prefix_loop
  dsimp only
  have hql := (dpl_iff q).1 hq
  split
  next hlt =>
    have hlen : pos.val < (specSrc source).length := by
      simp only [specSrc, List.length_map]
      scalar_tac
    have hd := drop_getD_cons (specSrc source) pos.val hlen
    step as ⟨b, hb⟩
    have hbv : b.val = (specSrc source).getD pos.val 0 := by
      rw [hb]
      exact byte_getD source pos.val (by scalar_tac)
    step with prefix_letter_eq as ⟨l, hl⟩
    rw [hd, ← hbv]
    split
    · rename_i h0
      have hnot : b.val ∉ letters := fun hm => letter_bit_pos _ hm (by rw [← hl, h0]; rfl)
      have hf : distinct_prefix_letters (q ++ [b.val]) = false := by
        cases h : distinct_prefix_letters (q ++ [b.val])
        · rfl
        · exact absurd ((dpl_snoc q b.val hq).1 h).1 hnot
      have hr : run q (b.val :: (specSrc source).drop (pos.val + 1)) = [] := by
        simp only [run, hf, Bool.false_eq_true, ↓reduceIte]
      simp only [WP.spec_ok, hr, List.length_nil, Nat.add_zero, List.append_nil, hs, and_self]
    · rename_i h0
      have hin : b.val ∈ letters := by
        by_contra hm
        apply h0
        have := letter_bit_zero _ hm
        scalar_tac
      simp only [lift, bind_ok]
      split
      · rename_i hne
        have hmem : lower b.val ∈ q.map lower := by
          rw [← seen_iff q hql.1 b.val hin, ← hs, ← hl]
          simp only [bne_iff_ne, ne_eq] at hne
          intro h
          apply hne
          scalar_tac
        have hf : distinct_prefix_letters (q ++ [b.val]) = false := by
          cases h : distinct_prefix_letters (q ++ [b.val])
          · rfl
          · exact absurd hmem ((dpl_snoc q b.val hq).1 h).2
        have hr : run q (b.val :: (specSrc source).drop (pos.val + 1)) = [] := by
          simp only [run, hf, Bool.false_eq_true, ↓reduceIte]
        simp only [WP.spec_ok, hr, List.length_nil, Nat.add_zero, List.append_nil, hs, and_self]
      · rename_i hne
        have hnm : lower b.val ∉ q.map lower := by
          rw [← seen_iff q hql.1 b.val hin, ← hs, ← hl]
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
          intro h
          apply h
          scalar_tac
        have hd2 : distinct_prefix_letters (q ++ [b.val]) = true := (dpl_snoc q b.val hq).2 ⟨hin, hnm⟩
        have hr : run q (b.val :: (specSrc source).drop (pos.val + 1)) =
            b.val :: run (q ++ [b.val]) ((specSrc source).drop (pos.val + 1)) := by
          simp only [run, hd2, ↓reduceIte]
        step as ⟨p1, hp1⟩
        apply WP.spec_mono (scan_prefix_loop_eq source p1 (seen ||| l) (q ++ [b.val]) hd2
          (by rw [UScalar.val_or, hs, hl, bits_snoc]))
        intro r hr2
        rw [hr, hp1] at *
        obtain ⟨g1, g2⟩ := hr2
        refine ⟨?_, ?_⟩
        · rw [g1, List.length_cons]
          scalar_tac
        · rw [g2, List.append_assoc, List.singleton_append]
  next hge =>
    have hnil : (specSrc source).drop pos.val = [] :=
      lexer.name.specSrc_drop_end source pos.val (by scalar_tac)
    simp only [WP.spec_ok, hnil, run, List.length_nil, Nat.add_zero, List.append_nil, hs, and_self]
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem scan_prefix_eq (source : Slice U8) (start : Usize) :
    scan_prefix source start ⦃ r => r.1.val = start.val +
        (string_prefix ((specSrc source).drop start.val)).length ∧
      r.2.val = prefix_bits (string_prefix ((specSrc source).drop start.val)) ⦄ := by
  unfold scan_prefix
  apply WP.spec_mono (scan_prefix_loop_eq source start 0#u8 [] rfl rfl)
  intro r hr
  rw [string_prefix_run]
  simpa using hr

end seedbed_python.lexer.string
