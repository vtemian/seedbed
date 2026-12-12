import Proofs.Lexical.StringKind
import Spec.Lexical.FStrings
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Strings

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re

def templateOf : seedbed_python.lexer.interpolated_string.Interpolation → Bool
  | .Format => false
  | .Template => true

def fwords : List (List Nat) := [[102], [102, 114], [114, 102]]

def twords : List (List Nat) := [[116], [116, 114], [114, 116]]

def interp_kind (B : Nat) : Option (Bool × Bool) :=
  if B = 8 then some (false, false) else if B = 10 then some (false, true)
  else if B = 16 then some (true, false) else if B = 18 then some (true, true) else none

theorem accepts_fstringprefix (p : List Nat) :
    fstringprefix.accepts p = decide (p.map lower ∈ fwords) := by
  have e1 : "f".toList.map Char.toNat = [102] := by decide
  have e2 : "fr".toList.map Char.toNat = [102, 114] := by decide
  have e3 : "rf".toList.map Char.toNat = [114, 102] := by decide
  apply Bool.eq_iff_iff.2
  simp only [fstringprefix, case_insensitive, List.map_cons, List.map_nil, accepts_alts,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, accepts_seqs_lower, e1, e2, e3,
    decide_eq_true_eq, fwords, List.mem_cons, List.not_mem_nil, or_false]

theorem accepts_tstringprefix (p : List Nat) :
    tstringprefix.accepts p = decide (p.map lower ∈ twords) := by
  have e1 : "t".toList.map Char.toNat = [116] := by decide
  have e2 : "tr".toList.map Char.toNat = [116, 114] := by decide
  have e3 : "rt".toList.map Char.toNat = [114, 116] := by decide
  apply Bool.eq_iff_iff.2
  simp only [tstringprefix, case_insensitive, List.map_cons, List.map_nil, accepts_alts,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, accepts_seqs_lower, e1, e2, e3,
    decide_eq_true_eq, twords, List.mem_cons, List.not_mem_nil, or_false]

theorem lower_small : ∀ x < 128, lower x ∈ base → x ∈ letters := by decide +kernel

theorem le_lower (x : Nat) : x ≤ lower x := by
  unfold lower
  split <;> scalar_tac

theorem base_small : ∀ y ∈ base, y < 128 := by decide

theorem lower_letters (x : Nat) (h : lower x ∈ base) : x ∈ letters :=
  lower_small x (Nat.lt_of_le_of_lt (le_lower x) (base_small _ h)) h

theorem interpolated_words : ∀ L ∈ fwords ++ twords, (∀ y ∈ L, y ∈ base) ∧ L.Nodup := by decide

theorem word_dpl (u : List Nat) (h : u.map lower ∈ fwords ++ twords) :
    distinct_prefix_letters u = true := by
  rw [dpl_iff]
  refine ⟨fun x hx => lower_letters x ((interpolated_words _ h).1 _ (List.mem_map_of_mem hx)),
    (interpolated_words _ h).2⟩

theorem interpolated_dpl (template : Bool) (u : List Nat)
    (h : (if template then tstringprefix else fstringprefix).accepts u = true) :
    distinct_prefix_letters u = true := by
  apply word_dpl
  rw [List.mem_append]
  cases template
  · left
    simpa [accepts_fstringprefix] using h
  · right
    simpa [accepts_tstringprefix] using h

theorem run_letters (b : Nat) (r : List Nat) (hb : b ∉ letters) :
    ∀ u q : List Nat, distinct_prefix_letters (q ++ u) = true → run q (u ++ b :: r) = u
  | [], q, h => by
    have hq : distinct_prefix_letters q = true := by rwa [List.append_nil] at h
    have hf : distinct_prefix_letters (q ++ [b]) = false := by
      cases hc : distinct_prefix_letters (q ++ [b])
      · rfl
      · exact absurd ((dpl_snoc q b hq).1 hc).1 hb
    simp [run, hf]
  | x :: u, q, h => by
    have hx : distinct_prefix_letters (q ++ [x]) = true :=
      dpl_append_left (q ++ [x]) u (by rw [List.append_assoc]; exact h)
    have ih := run_letters b r hb u (q ++ [x]) (by rw [List.append_assoc]; exact h)
    simp [run, hx, ih]

theorem string_prefix_letters (u : List Nat) (b : Nat) (r : List Nat)
    (hu : distinct_prefix_letters u = true) (hb : b ∉ letters) :
    string_prefix (u ++ b :: r) = u := by
  rw [string_prefix_run]
  exact run_letters b r hb u [] (by rwa [List.nil_append])

theorem start_seq (P : Re) (p : List Nat) (q : Nat) (rest : List Nat)
    (hP : ∀ u, P.accepts u = true → distinct_prefix_letters u = true)
    (hsp : string_prefix (p ++ q :: rest) = p) (v : List Nat)
    (hv : (seq P string_quote).accepts v = true) (hpre : v <+: p ++ q :: rest) :
    ∃ x, (x = 39 ∨ x = 34) ∧ (v = p ++ [x] ∨ v = p ++ [x, x, x]) := by
  obtain ⟨u, v', rfl, hu, hv'⟩ := (accepts_seq _ _ _).1 hv
  obtain ⟨x, hx, hxv⟩ := sq_accepts v' hv'
  obtain ⟨t, ht⟩ := hpre
  have hxn : x ∉ letters := by rcases hx with rfl | rfl <;> decide
  have hu' : u = p := by
    rw [← hsp, ← ht]
    rcases hxv with rfl | rfl
    · rw [List.append_assoc, List.singleton_append, string_prefix_letters u x t (hP u hu) hxn]
    · rw [List.append_assoc, List.cons_append,
        string_prefix_letters u x _ (hP u hu) hxn]
  subst hu'
  exact ⟨x, hx, hxv.imp (congrArg (u ++ ·)) (congrArg (u ++ ·))⟩

theorem start_longest (template : Bool) (w : List Nat) (q : Nat) (rest : List Nat)
    (hq : q = 39 ∨ q = 34) (hw : w.drop (string_prefix w).length = q :: rest)
    (hp : (if template then tstringprefix else fstringprefix).accepts (string_prefix w) = true) :
    (if template then TSTRING_START else FSTRING_START).longest w =
      some ((string_prefix w).length + if rest.getD 0 0 = q ∧ rest.getD 1 0 = q then 3 else 1) := by
  have hS : (if template then TSTRING_START else FSTRING_START) =
      seq (if template then tstringprefix else fstringprefix) string_quote := by
    cases template <;> rfl
  have hP := interpolated_dpl template
  rw [hS]
  generalize (if template then tstringprefix else fstringprefix) = P at hp hP
  have htake : w.take (string_prefix w).length = string_prefix w := by
    rw [string_prefix_run]
    exact (run_spec w [] rfl).1
  generalize hsp : string_prefix w = p at hw hp htake
  have hwp : w = p ++ q :: rest := by rw [← htake, ← hw, List.take_append_drop]
  subst hwp
  have key := start_seq P p q rest hP hsp
  have hlen : ∀ m, m ≤ (p ++ q :: rest).length → ((p ++ q :: rest).take m).length = m :=
    fun m hm => by rw [List.length_take, Nat.min_eq_left hm]
  rw [longest_eq_some]
  by_cases ht : rest.getD 0 0 = q ∧ rest.getD 1 0 = q
  · simp only [ht, and_self, ↓reduceIte]
    obtain ⟨r', rfl⟩ : ∃ r', rest = q :: q :: r' := by
      rcases rest with _ | ⟨a, _ | ⟨b, r'⟩⟩
      · rcases hq with rfl | rfl <;> simp at ht
      · rcases hq with rfl | rfl <;> simp at ht
      · simp only [List.getD_cons_zero, List.getD_cons_succ] at ht
        rw [ht.1, ht.2]
        exact ⟨r', rfl⟩
    have h3 : (p ++ q :: q :: q :: r').take (p.length + 3) = p ++ [q, q, q] := by
      rw [List.take_length_add_append]
      rfl
    refine ⟨by simp, ?_, fun m hm hle => ?_⟩
    · rw [h3, accepts_seq]
      exact ⟨p, [q, q, q], rfl, hp, (sq_accepts_of q hq).2⟩
    · cases hc : (seq P string_quote).accepts ((p ++ q :: q :: q :: r').take m)
      · rfl
      · obtain ⟨x, _, hv | hv⟩ := key _ hc (List.take_prefix _ _) <;>
        · have h1 := congrArg List.length hv
          rw [hlen m hle] at h1
          simp only [List.length_append, List.length_cons, List.length_nil] at h1
          scalar_tac
  · simp only [ht, ↓reduceIte]
    have h1 : (p ++ q :: rest).take (p.length + 1) = p ++ [q] := by
      rw [List.take_length_add_append]
      rfl
    refine ⟨by simp, ?_, fun m hm hle => ?_⟩
    · rw [h1, accepts_seq]
      exact ⟨p, [q], rfl, hp, (sq_accepts_of q hq).1⟩
    · cases hc : (seq P string_quote).accepts ((p ++ q :: rest).take m)
      · rfl
      · obtain ⟨x, _, hv | hv⟩ := key _ hc (List.take_prefix _ _)
        · have h2 := congrArg List.length hv
          rw [hlen m hle] at h2
          simp only [List.length_append, List.length_cons, List.length_nil] at h2
          scalar_tac
        · have h2 := congrArg List.length hv
          rw [hlen m hle] at h2
          simp only [List.length_append, List.length_cons, List.length_nil] at h2
          subst h2
          rw [List.take_length_add_append] at hv
          have hv' := List.append_cancel_left hv
          exfalso
          apply ht
          rcases rest with _ | ⟨a, _ | ⟨b, r'⟩⟩
          · simp at hv'
          · simp at hv'
          · simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at hv'
            obtain ⟨e1, e2, e3, -⟩ := hv'
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            rw [e1, e2, e3]
            exact ⟨rfl, rfl⟩

theorem raw_letter : ∀ x ∈ letters, oneOf "rR" x = (lower x == 114) := by decide

theorem raw_lower (p : List Nat) (h : ∀ x ∈ p, x ∈ letters) :
    raw_prefix p = (p.map lower).any (· == 114) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [raw_prefix, List.any_cons, List.map_cons] at ih ⊢
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy)), raw_letter x (h x List.mem_cons_self)]

theorem words_interp : ∀ L ∈ words 5, L.Nodup →
    interp_kind (prefix_bits L) =
      if decide (L ∈ fwords) then some (false, L.any (· == 114))
      else if decide (L ∈ twords) then some (true, L.any (· == 114)) else none := by
  decide +kernel

theorem prefix_interp (w : List Nat) :
    interp_kind (prefix_bits (string_prefix w)) =
      if fstringprefix.accepts (string_prefix w) then some (false, raw_prefix (string_prefix w))
      else if tstringprefix.accepts (string_prefix w) then
        some (true, raw_prefix (string_prefix w))
      else none := by
  have hd := (dpl_iff _).1 (string_prefix_dpl w)
  have hb : ∀ y ∈ (string_prefix w).map lower, y ∈ base := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (letter_facts x (hd.1 x hx)).2.2
  have hlen : ((string_prefix w).map lower).length ≤ 5 := by
    rw [List.length_map]
    exact dpl_le _ (string_prefix_dpl w)
  have hk := words_interp _ (mem_words 5 _ hb hlen) hd.2
  rw [bits_lower _ hd.1] at hk
  rw [hk, accepts_fstringprefix, accepts_tstringprefix, raw_lower _ hd.1]

theorem dispatch_some (p : List Nat) (t r : Bool)
    (h : some (t, r) = if fstringprefix.accepts p then some (false, raw_prefix p)
      else if tstringprefix.accepts p then some (true, raw_prefix p) else none) :
    (if t then tstringprefix else fstringprefix).accepts p = true ∧ r = raw_prefix p ∧
      (t = true → fstringprefix.accepts p = false) := by
  cases hf : fstringprefix.accepts p <;> cases ht : tstringprefix.accepts p <;>
    simp only [hf, ht, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [hf, ht]

end Proofs.Lexical.Strings

namespace seedbed_python.lexer.string

open parser Proofs.Lexical.Strings Spec.Lexical

theorem interpolation_eq (pfx : U8) :
    interpolation pfx ⦃ o => o.map (fun kr => (templateOf kr.1, kr.2)) = interp_kind pfx.val ⦄ := by
  unfold interpolation
  split_ifs with h1 h2 h3 h4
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
  · simp only [WP.spec_ok, Option.map_none, interp_kind]
    have n1 : pfx.val ≠ 8 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    have n2 : pfx.val ≠ 10 := fun h => h2 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    have n3 : pfx.val ≠ 16 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    have n4 : pfx.val ≠ 18 := fun h => h4 (UScalar.eq_of_val_eq (by rw [h]; decide +kernel))
    simp [n1, n2, n3, n4]

theorem interpolation_prefix_eq (pfx : U8) (w : List Nat)
    (h : pfx.val = prefix_bits (string_prefix w)) :
    interpolation pfx ⦃ o => o.map (fun kr => (templateOf kr.1, kr.2)) =
      if fstringprefix.accepts (string_prefix w) then some (false, raw_prefix (string_prefix w))
      else if tstringprefix.accepts (string_prefix w) then
        some (true, raw_prefix (string_prefix w))
      else none ⦄ := by
  rw [← prefix_interp, ← h]
  exact interpolation_eq pfx

end seedbed_python.lexer.string
