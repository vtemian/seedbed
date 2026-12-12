import Proofs.Cursor
import Proofs.Lexical.StringPrefix
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Strings

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re

def prefix_words : List (List Nat) := [[114], [117], [98], [98, 114], [114, 98]]

def base : List Nat := [98, 114, 117, 102, 116]

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [] :: (words n).flatMap fun L => base.map (· :: L)

def lit_kind (B : Nat) : Option Bool :=
  if B = 0 ∨ B = 2 ∨ B = 4 then some false else if B = 1 ∨ B = 3 then some true else none

theorem accepts_seqs_lower (l : List Char) (w : List Nat) :
    (seqs (l.map fun ch => char fun b => lower b == ch.toNat)).accepts w = true ↔
      w.map lower = l.map Char.toNat := by
  induction l generalizing w with
  | nil =>
    rw [List.map_nil, show seqs [] = empty from rfl, accepts_empty, List.isEmpty_iff]
    simp
  | cons ch rest ih =>
    cases rest with
    | nil =>
      rw [List.map_cons, List.map_nil, show ∀ r : Re, seqs [r] = r from fun _ => rfl,
        accepts_char]
      constructor
      · rintro ⟨c, rfl, hc⟩
        simpa using hc
      · intro h
        cases w with
        | nil => simp at h
        | cons c v =>
          cases v with
          | nil => exact ⟨c, rfl, by simpa using h⟩
          | cons _ _ => simp at h
    | cons d rest =>
      simp only [List.map_cons] at ih ⊢
      rw [show ∀ (a b : Re) (rs : List Re), seqs (a :: b :: rs) = seq a (seqs (b :: rs)) from
          fun _ _ _ => rfl, accepts_seq]
      constructor
      · rintro ⟨u, v, rfl, hu, hv⟩
        obtain ⟨c, rfl, hc⟩ := (accepts_char _ u).1 hu
        rw [List.singleton_append, List.map_cons, (ih v).1 hv]
        simp only [beq_iff_eq] at hc
        rw [hc]
      · intro h
        cases w with
        | nil => simp at h
        | cons c v =>
          simp only [List.map_cons, List.cons.injEq] at h
          refine ⟨[c], v, rfl, ?_, (ih v).2 h.2⟩
          rw [accepts_char_single]
          simp [h.1]

theorem accepts_stringprefix (p : List Nat) :
    stringprefix.accepts p = decide (p.map lower ∈ prefix_words) := by
  have e1 : "r".toList.map Char.toNat = [114] := by decide
  have e2 : "u".toList.map Char.toNat = [117] := by decide
  have e3 : "b".toList.map Char.toNat = [98] := by decide
  have e4 : "br".toList.map Char.toNat = [98, 114] := by decide
  have e5 : "rb".toList.map Char.toNat = [114, 98] := by decide
  apply Bool.eq_iff_iff.2
  simp only [stringprefix, case_insensitive, List.map_cons, List.map_nil, accepts_alts,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, accepts_seqs_lower, e1, e2, e3,
    e4, e5, decide_eq_true_eq, prefix_words, List.mem_cons, List.not_mem_nil, or_false]

theorem letter_facts : ∀ x ∈ letters, letter_bit (lower x) = letter_bit x ∧
    oneOf "bB" x = (lower x == 98) ∧ lower x ∈ base := by
  decide

theorem bits_lower (p : List Nat) (h : ∀ x ∈ p, x ∈ letters) :
    prefix_bits (p.map lower) = prefix_bits p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [List.map_cons, prefix_bits, prefix_bits, ih (fun y hy => h y (List.mem_cons_of_mem x hy)),
      (letter_facts x (h x List.mem_cons_self)).1]

theorem bytes_lower (p : List Nat) (h : ∀ x ∈ p, x ∈ letters) :
    bytes_prefix p = (p.map lower).any (· == 98) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [bytes_prefix, List.any_cons, List.map_cons] at ih ⊢
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy)),
      (letter_facts x (h x List.mem_cons_self)).2.1]

theorem mem_words : ∀ (n : Nat) (L : List Nat), (∀ x ∈ L, x ∈ base) → L.length ≤ n → L ∈ words n
  | 0, [], _, _ => by simp [words]
  | 0, _ :: _, _, hl => by simp at hl
  | n + 1, [], _, _ => by simp [words]
  | n + 1, x :: L, h, hl => by
    simp only [words, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    exact ⟨L, mem_words n L (fun y hy => h y (List.mem_cons_of_mem x hy)) (by simpa using hl),
      x, h x List.mem_cons_self, rfl⟩

theorem words_kind : ∀ L ∈ words 5, L.Nodup →
    lit_kind (prefix_bits L) =
      if (L.isEmpty || decide (L ∈ prefix_words)) then some (L.any (· == 98)) else none := by
  decide +kernel

theorem prefix_kind (w : List Nat) :
    lit_kind (prefix_bits (string_prefix w)) =
      if incompatible_prefix (string_prefix w) then none
      else some (bytes_prefix (string_prefix w)) := by
  have hdp := string_prefix_dpl w
  have hd := (dpl_iff _).1 hdp
  have hb : ∀ y ∈ (string_prefix w).map lower, y ∈ base := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (letter_facts x (hd.1 x hx)).2.2
  have hlen : ((string_prefix w).map lower).length ≤ 5 := by
    rw [List.length_map]
    exact dpl_le _ hdp
  have hk := words_kind _ (mem_words 5 _ hb hlen) hd.2
  rw [bits_lower _ hd.1] at hk
  rw [hk]
  unfold incompatible_prefix
  rw [accepts_stringprefix, bytes_lower _ hd.1, List.isEmpty_map]
  generalize ((string_prefix w).isEmpty || decide (List.map lower (string_prefix w) ∈ prefix_words)) = c
  cases c <;> rfl

theorem sq_accepts (u : List Nat) (h : string_quote.accepts u = true) :
    ∃ x, (x = 39 ∨ x = 34) ∧ (u = [x] ∨ u = [x, x, x]) := by
  have e1 : ascii "'" = [39] := by decide
  have e2 : ascii "\"" = [34] := by decide
  have e3 : ascii "'''" = [39, 39, 39] := by decide
  have e4 : ascii "\"\"\"" = [34, 34, 34] := by decide
  rw [string_quote, accepts_alts] at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, accepts_lit, e1, e2, e3,
    e4, beq_iff_eq] at h
  rcases h with h | h | h | h
  · exact ⟨39, Or.inl rfl, Or.inl h⟩
  · exact ⟨34, Or.inr rfl, Or.inl h⟩
  · exact ⟨39, Or.inl rfl, Or.inr h⟩
  · exact ⟨34, Or.inr rfl, Or.inr h⟩

theorem sq_accepts_of (x : Nat) (hx : x = 39 ∨ x = 34) :
    string_quote.accepts [x] = true ∧ string_quote.accepts [x, x, x] = true := by
  have e1 : ascii "'" = [39] := by decide
  have e2 : ascii "\"" = [34] := by decide
  have e3 : ascii "'''" = [39, 39, 39] := by decide
  have e4 : ascii "\"\"\"" = [34, 34, 34] := by decide
  rw [string_quote, accepts_alts, accepts_alts]
  rcases hx with rfl | rfl <;> simp [accepts_lit, e1, e2, e3, e4]

theorem single_longest (q : Nat) (hq : q = 39 ∨ q = 34) (rest : List Nat)
    (ht : ¬(rest.getD 0 0 = q ∧ rest.getD 1 0 = q)) : string_quote.longest (q :: rest) = some 1 := by
  rw [longest_eq_some]
  refine ⟨by simp, by simpa using (sq_accepts_of q hq).1, fun m hm hle => ?_⟩
  cases hc : string_quote.accepts ((q :: rest).take m)
  · rfl
  · obtain ⟨x, _, hu | hu⟩ := sq_accepts _ hc
    · have h1 := congrArg List.length hu
      rw [List.length_take, Nat.min_eq_left hle] at h1
      simp only [List.length_singleton] at h1
      scalar_tac
    · have h3 := congrArg List.length hu
      rw [List.length_take, Nat.min_eq_left hle] at h3
      simp only [List.length_cons, List.length_nil] at h3
      subst h3
      exfalso
      apply ht
      rcases rest with _ | ⟨a, _ | ⟨b, r'⟩⟩
      · simp at hle
      · simp at hle
      · simp at hu ⊢
        scalar_tac

theorem triple_longest (q : Nat) (hq : q = 39 ∨ q = 34) (r : List Nat) :
    string_quote.longest (q :: q :: q :: r) = some 3 := by
  rw [longest_eq_some]
  refine ⟨by simp, by simpa using (sq_accepts_of q hq).2, fun m hm hle => ?_⟩
  cases hc : string_quote.accepts ((q :: q :: q :: r).take m)
  · rfl
  · obtain ⟨x, _, hu | hu⟩ := sq_accepts _ hc <;>
    · have h1 := congrArg List.length hu
      rw [List.length_take, Nat.min_eq_left hle] at h1
      simp only [List.length_cons, List.length_nil] at h1
      scalar_tac

theorem opening_eq (q : Nat) (hq : q = 39 ∨ q = 34) (rest : List Nat) :
    opening (q :: rest) = some ⟨q, decide (rest.getD 0 0 = q ∧ rest.getD 1 0 = q)⟩ := by
  by_cases ht : rest.getD 0 0 = q ∧ rest.getD 1 0 = q
  · rcases rest with _ | ⟨a, _ | ⟨b, r'⟩⟩
    · rcases hq with rfl | rfl <;> simp at ht
    · rcases hq with rfl | rfl <;> simp at ht
    · simp only [List.getD_cons_zero, List.getD_cons_succ] at ht
      rw [ht.1, ht.2]
      simp [opening, triple_longest q hq r']
  · have ht' : decide (rest.getD 0 0 = q ∧ rest.getD 1 0 = q) = false := decide_eq_false ht
    rw [ht']
    simp [opening, single_longest q hq rest ht]

theorem short_open (bytes : Bool) (q : Nat) (hq : q = 39 ∨ q = 34) (j qa : Nat) (rest : List Nat) :
    res bytes (shortstring q) j qa (q :: rest) = res bytes (short_body q) (j + 1) qa rest := by
  have hB := short_body_spec q hq
  have c1 : Classes (shortstring q) := ⟨classes_quote q, hB.classes⟩
  apply res_step bytes _ _ q j qa rest (quote_lt q _ hB)
  apply step_cons _ _ q rest _ rfl c1 hB.classes hB.live
  rw [shortstring_eq, den_deriv_seq_char]
  simp [Lang.one_mul']

theorem long_open (bytes : Bool) (q : Nat) (hq : q = 39 ∨ q = 34) (j qa : Nat) (rest : List Nat) :
    res bytes (longstring q) j qa (q :: q :: q :: rest) =
      res bytes (long_body q) (j + 1 + 1 + 1) qa rest := by
  have hB := long_body_spec q hq
  have hc := classes_quote q
  have hlt := quote_lt q _ hB
  have l1 : ∃ v, (seq (char (· == q)) (long_body q)).accepts v = true := by
    obtain ⟨v, hv⟩ := hB.live
    exact ⟨q :: v, by rw [accepts_seq_char_cons]; simp [hv]⟩
  have l2 : ∃ v, (seq (char (· == q)) (seq (char (· == q)) (long_body q))).accepts v = true := by
    obtain ⟨v, hv⟩ := l1
    exact ⟨q :: v, by rw [accepts_seq_char_cons]; simp [hv]⟩
  have c1 : Classes (seq (char (· == q)) (long_body q)) := ⟨hc, hB.classes⟩
  have c2 : Classes (seq (char (· == q)) (seq (char (· == q)) (long_body q))) := ⟨hc, c1⟩
  have c3 : Classes (seq (char (· == q)) (seq (char (· == q)) (seq (char (· == q)) (long_body q)))) :=
    ⟨hc, c2⟩
  have d : ∀ b : Re, den ((seq (char (· == q)) b).deriv q) = den b := fun b => by
    rw [den_deriv_seq_char]
    simp [Lang.one_mul']
  rw [longstring_eq,
    res_step bytes _ _ q j qa _ hlt
      (step_cons _ _ q _ (d _) rfl c3 c2 l2),
    res_step bytes _ _ q (j + 1) qa _ hlt
      (step_cons _ _ q _ (d _) rfl c2 c1 l1),
    res_step bytes _ _ q (j + 1 + 1) qa _ hlt
      (step_cons _ _ q _ (d _) rfl c1 hB.classes hB.live)]

theorem held_eq (p read : List Nat) : held_characters p read = held (bytes_prefix p) read := rfl

theorem strings_eq (s : List Nat) (i q : Nat) (hq : q = 39 ∨ q = 34) (rest : List Nat)
    (hw : s.drop (i + (string_prefix (s.drop i)).length) = q :: rest) :
    (strings s i).map Spec.Tok.stop =
      if incompatible_prefix (string_prefix (s.drop i)) then .error (.UnexpectedByte i)
      else res (bytes_prefix (string_prefix (s.drop i)))
        (stringcontent ⟨q, decide (rest.getD 0 0 = q ∧ rest.getD 1 0 = q)⟩)
        (i + (string_prefix (s.drop i)).length) (i + (string_prefix (s.drop i)).length)
        (q :: rest) := by
  unfold strings
  simp only [hw, opening_eq q hq rest, held_eq]
  generalize string_prefix (s.drop i) = p
  generalize stringcontent _ = body
  generalize i + p.length = j
  cases hi : incompatible_prefix p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold res unterminated
    generalize hR : reach body (q :: rest) = R
    cases h1 : held (bytes_prefix p) ((q :: rest).take R) with
    | some k => cases h2 : body.longest (q :: rest) <;> simp [Except.map]
    | none =>
      cases h2 : body.longest (q :: rest) with
      | none => simp [Except.map]
      | some n =>
        have hn : R = n := by rw [← hR, reach, h2]; rfl
        simp [Except.map, hn]
  · simp [Except.map]

end Proofs.Lexical.Strings

namespace seedbed_python.lexer.string

open parser Proofs.Lexical.Strings Spec.Lexical

theorem literal_eq (pfx : U8) : literal pfx ⦃ o => o.map bytes_of = lit_kind pfx.val ⦄ := by
  unfold literal
  split_ifs with h1 h2 h3 h4 h5
  · subst h1
    simp only [WP.spec_ok]
    decide +kernel
  · subst h2
    simp only [WP.spec_ok]
    decide +kernel
  · subst h3
    simp only [WP.spec_ok]
    decide +kernel
  · subst h4
    simp only [WP.spec_ok]
    decide +kernel
  · subst h5
    simp only [WP.spec_ok]
    decide +kernel
  · simp only [WP.spec_ok, Option.map_none, lit_kind]
    have n1 : pfx.val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    have n2 : pfx.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    have n3 : pfx.val ≠ 4 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    have n4 : pfx.val ≠ 1 := fun h => h4 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    have n5 : pfx.val ≠ 3 := fun h => h5 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    simp [n1, n2, n3, n4, n5]

theorem literal_prefix_eq (pfx : U8) (w : List Nat) (h : pfx.val = prefix_bits (string_prefix w)) :
    literal pfx ⦃ o => o.map bytes_of = if incompatible_prefix (string_prefix w) then none
      else some (bytes_prefix (string_prefix w)) ⦄ := by
  rw [← prefix_kind, ← h]
  exact literal_eq pfx

end seedbed_python.lexer.string
