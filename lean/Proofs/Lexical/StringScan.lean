import Aeneas
import SeedbedPython.Funs
import Proofs.String
import Proofs.Lexical.Bridge
import Proofs.Lexical.Decode
import Proofs.Lexical.Names
import Proofs.Lexical.StringRes
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Strings

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re

def bytes_of : seedbed_python.lexer.string.Literal → Bool
  | .Text => false
  | .Bytes => true

theorem long_one_nullable (q : Nat) : (long_one q).nullable = false := by
  simp only [long_one, nullable, longstringitem_nullable, Bool.false_and, Bool.or_false]

theorem long_two_nullable (q : Nat) : (long_two q).nullable = false := by
  simp only [long_two, nullable, longstringitem_nullable, Bool.false_and, Bool.or_false]

theorem long_newline (q : Nat) (hq : q = 39 ∨ q = 34) :
    den ((long_body q).deriv 10) = den (long_body q) := by
  rw [long_trans, den_long_item, den_item, den_newline]
  rcases hq with rfl | rfl <;> simp [Lang.zero_mul', Lang.one_mul']

theorem long_one_congr (q : Nat) (hq : q = 39 ∨ q = 34) (v : List Nat)
    (hv : ¬(v.getD 0 0 = q ∧ v.getD 1 0 = q)) :
    (long_one q).longest v = (long_body q).longest v ∧
      (long_one q).scanned v = (long_body q).scanned v := by
  have hC1 := classes_long_one q hq
  have hC0 := classes_long q hq
  have hC2 := classes_long_two q hq
  cases v with
  | nil =>
    rw [(nil_dead _ (long_one_nullable q)).1, (nil_dead _ (long_one_nullable q)).2,
      (nil_dead (long_body q) rfl).1, (nil_dead (long_body q) rfl).2]
    exact ⟨rfl, rfl⟩
  | cons c v =>
    by_cases hc : c = q
    · subst hc
      have hv' : v.getD 0 0 ≠ c := fun h => hv ⟨rfl, h⟩
      have a1 := step_cons (long_one c) (long_two c) c v (long_one_quote c hq) (long_one_nullable c)
        hC1 hC2 (long_two_live c hq)
      have a0 := step_cons (long_body c) (long_one c) c v (long_quote c hq) rfl hC0 hC1
        (long_one_live c hq)
      have b : (long_two c).longest v = (long_one c).longest v ∧
          (long_two c).scanned v = (long_one c).scanned v := by
        cases v with
        | nil =>
          rw [(nil_dead _ (long_two_nullable c)).1, (nil_dead _ (long_two_nullable c)).2,
            (nil_dead _ (long_one_nullable c)).1, (nil_dead _ (long_one_nullable c)).2]
          exact ⟨rfl, rfl⟩
        | cons d v =>
          have hd : d ≠ c := hv'
          exact cons_congr _ _ d v ((long_two_other c d hd).trans (long_one_other c d hd).symm)
            (by rw [long_two_nullable, long_one_nullable]) hC2 hC1
      rw [a1.1, a1.2, a0.1, a0.2, b.1, b.2]
      exact ⟨rfl, rfl⟩
    · exact cons_congr _ _ c v (long_one_other q c hc) (by rw [long_one_nullable]; rfl) hC1 hC0

theorem triple_close (bytes : Bool) (q : Nat) (hq : q = 39 ∨ q = 34) (s : List Nat) (p qa : Nat)
    (hp : p + 2 < s.length) (h0 : s.getD p 0 = q) (h1 : s.getD (p + 1) 0 = q)
    (h2 : s.getD (p + 2) 0 = q) :
    res bytes (long_body q) p qa (s.drop p) = .ok (p + 1 + 1 + 1) := by
  have hB := long_body_spec q hq
  have hql := quote_lt _ _ hB
  have h2' : s.getD (p + 1 + 1) 0 = q := h2
  rw [drop_getD_cons s p (by scalar_tac), drop_getD_cons s (p + 1) (by scalar_tac),
    drop_getD_cons s (p + 1 + 1) (by scalar_tac), h0, h1, h2',
    res_step bytes (long_body q) (long_one q) q p qa _ hql
      (step_cons _ _ q _ (long_quote q hq) rfl (classes_long q hq) (classes_long_one q hq)
        (long_one_live q hq)),
    res_step bytes (long_one q) (long_two q) q (p + 1) qa _ hql
      (step_cons _ _ q _ (long_one_quote q hq) (long_one_nullable q) (classes_long_one q hq)
        (classes_long_two q hq) (long_two_live q hq)),
    res_step bytes (long_two q) empty q (p + 1 + 1) qa _ hql
      (step_cons _ _ q _ ((long_two_quote q hq).trans den_empty.symm) (long_two_nullable q)
        (classes_long_two q hq) trivial ⟨[], rfl⟩),
    res_empty]

theorem tq_adv (bytes : Bool) (q : Nat) (hq : q = 39 ∨ q = 34) (s : List Nat) (p qa : Nat)
    (hp : p < s.length) (h0 : s.getD p 0 = q) (hn : ¬(s.getD (p + 1) 0 = q ∧ s.getD (p + 2) 0 = q)) :
    Adv bytes (long_body q) s p qa (res bytes (long_body q) p qa (s.drop p)) (skip bytes s p qa) := by
  have hB := long_body_spec q hq
  have hql := quote_lt _ _ hB
  have e : skip bytes s p qa = .ok (p + 1) := by
    simp only [skip, cend, h0]
    rcases hq with rfl | rfl <;> simp
  rw [e]
  refine ⟨by scalar_tac, by scalar_tac, ?_⟩
  rw [drop_getD_cons s p hp, h0, res_step bytes (long_body q) (long_one q) q p qa _ hql
    (step_cons _ _ q _ (long_quote q hq) rfl (classes_long q hq) (classes_long_one q hq)
      (long_one_live q hq))]
  exact res_congr _ _ _ _ _ _ (long_one_congr q hq _
    (by rw [Spec.Lexical.drop_getD, Spec.Lexical.drop_getD]; exact hn))

end Proofs.Lexical.Strings

namespace seedbed_python.lexer.string

open parser Proofs.Lexical.Strings Spec.Lexical Proofs.Lexical.Re

theorem byte_getD (source : Slice U8) (i : Nat) (h : i < source.val.length) :
    (source.val[i]).val = (specSrc source).getD i 0 := by
  simp [specSrc, List.getD_eq_getElem?_getD, h]

theorem character_end_eq (source : Slice U8) (pos : Usize) (kind : Literal)
    (hp : pos.val < source.length) :
    character_end source pos kind ⦃ x => specEnd x = cend (bytes_of kind) (specSrc source) pos.val ⦄ := by
  unfold character_end
  step as ⟨byte, hbyte⟩
  have hb : byte.val = (specSrc source).getD pos.val 0 := by
    rw [hbyte]
    exact byte_getD source pos.val (by scalar_tac)
  split
  · rename_i h13
    have e13 : (specSrc source).getD pos.val 0 = 13 := by rw [← hb, h13]; rfl
    step as ⟨i, hi⟩
    step with lexer.name.byte_at_getD as ⟨i1, hi1⟩
    split
    · rename_i h10
      have e10 : (specSrc source).getD (pos.val + 1) 0 = 10 := by rw [← hi, ← hi1, h10]; rfl
      have hp1 : pos.val + 1 < source.length :=
        lexer.name.lt_of_getD source _ (by rw [e10]; decide)
      step as ⟨i2, hi2⟩
      simp only [specEnd, cend, e13, e10, and_self, ↓reduceIte, hi2]
    · rename_i h10
      have n10 : (specSrc source).getD (pos.val + 1) 0 ≠ 10 := by
        rw [← hi, ← hi1]
        intro h
        apply h10
        scalar_tac
      split
      · simp only [WP.spec_ok, specEnd, cend, e13, n10, and_false, ↓reduceIte, hi]
        simp
      · rename_i hlt
        exfalso
        apply hlt
        rw [h13]
        decide
  · rename_i h13
    have n13 : (specSrc source).getD pos.val 0 ≠ 13 := by
      rw [← hb]
      intro h
      apply h13
      scalar_tac
    split
    · rename_i hlt
      have l128 : (specSrc source).getD pos.val 0 < 128 := by rw [← hb]; scalar_tac
      step as ⟨i, hi⟩
      simp only [specEnd, cend, n13, false_and, l128, ↓reduceIte, hi]
    · rename_i hlt
      have g128 : ¬ (specSrc source).getD pos.val 0 < 128 := by rw [← hb]; scalar_tac
      have hbig : 0x80 ≤ (source.val[pos.val]!).val := by
        rw [← lexer.name.specSrc_getD source pos.val hp, ← hb]
        scalar_tac
      cases kind
      · simp only []
        step with lexer.name.decode_spec_eq source pos hp hbig as ⟨o, ho⟩
        cases o with
        | none =>
          have hd : Spec.Lexical.decode ((specSrc source).drop pos.val) = none := by rw [← ho]; rfl
          simp only [WP.spec_ok, specEnd, specErr, cend, n13, false_and, g128, bytes_of,
            ↓reduceIte, hd, Bool.false_eq_true]
        | some p =>
          obtain ⟨c, w⟩ := p
          have hd : Spec.Lexical.decode ((specSrc source).drop pos.val) = some (c.val, w.val) := by
            rw [← ho]
            rfl
          obtain ⟨_, _, hw⟩ := Spec.Lexical.decode_width _ _ _ hd
          simp only [List.length_drop, specSrc, List.length_map] at hw
          simp only []
          step as ⟨i, hi⟩
          simp only [specEnd, cend, n13, false_and, g128, bytes_of, ↓reduceIte, hd, hi,
            Bool.false_eq_true]
      · simp only [WP.spec_ok, specEnd, specErr, cend, n13, false_and, g128, bytes_of, ↓reduceIte]

theorem skip_character_eq (source : Slice U8) (pos quote_at : Usize) (kind : Literal)
    (hp : pos.val < source.length) :
    skip_character source pos quote_at kind ⦃ x => specEnd x =
      skip (bytes_of kind) (specSrc source) pos.val quote_at.val ⦄ := by
  unfold skip_character unterminated
  step as ⟨b, hb⟩
  have hbv : b.val = (specSrc source).getD pos.val 0 := by
    rw [hb]
    exact byte_getD source pos.val (by scalar_tac)
  split
  · rename_i h92
    have n92 : (specSrc source).getD pos.val 0 ≠ 92 := by
      rw [← hbv]
      intro h
      simp only [bne_iff_ne, ne_eq] at h92
      apply h92
      scalar_tac
    apply WP.spec_mono (character_end_eq source pos kind hp)
    intro x hx
    rw [hx]
    simp only [skip, n92, ↓reduceIte]
  · rename_i h92
    have e92 : (specSrc source).getD pos.val 0 = 92 := by
      rw [← hbv]
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h92
      rw [h92]
      rfl
    step as ⟨n, hn⟩
    split
    · rename_i hend
      have hl : (specSrc source).length ≤ pos.val + 1 := by
        simp only [specSrc, List.length_map]
        scalar_tac
      step*
      simp only [specEnd, specErr, skip, e92, ↓reduceIte, hl]
    · rename_i hend
      have hl : ¬ (specSrc source).length ≤ pos.val + 1 := by
        simp only [specSrc, List.length_map]
        scalar_tac
      apply WP.spec_mono (character_end_eq source n kind (by scalar_tac))
      intro x hx
      rw [hx, hn]
      simp only [skip, e92, hl, ↓reduceIte]

theorem scan_single_loop_eq (source : Slice U8) (quote_at : Usize) (kind : Literal) (quote : U8)
    (pos : Usize) (hq : quote.val = 39 ∨ quote.val = 34) :
    scan_single_loop source quote_at kind quote pos ⦃ x => specEnd x =
      res (bytes_of kind) (short_body quote.val) pos.val quote_at.val
        ((specSrc source).drop pos.val) ⦄ := by
  have hB := short_body_spec quote.val hq
  have hql := quote_lt _ _ hB
  unfold scan_single_loop unterminated
  dsimp only
  split
  next hlt =>
    have hlen : pos.val < (specSrc source).length := by
      simp only [specSrc, List.length_map]
      scalar_tac
    have hd := drop_getD_cons (specSrc source) pos.val hlen
    step as ⟨byte, hbyte⟩
    have hb : byte.val = (specSrc source).getD pos.val 0 := by
      rw [hbyte]
      exact byte_getD source pos.val (by scalar_tac)
    split
    · rename_i heq
      have hbq : (specSrc source).getD pos.val 0 = quote.val := by rw [← hb, heq]
      step as ⟨e, he⟩
      simp only [specEnd]
      rw [hd, hbq, res_step _ _ Re.empty _ _ _ _ hql
        (step_cons _ _ _ _ ((short_quote _ hq).trans den_empty.symm) hB.not_nullable hB.classes
          trivial ⟨[], rfl⟩), res_empty, he]
    · rename_i hne
      have hbq : (specSrc source).getD pos.val 0 ≠ quote.val := by
        rw [← hb]
        intro h
        apply hne
        scalar_tac
      step with cursor.is_line_end_val as ⟨le, hle⟩
      split
      · rename_i hl
        have hlend : (specSrc source).getD pos.val 0 = 10 ∨ (specSrc source).getD pos.val 0 = 13 := by
          rw [← hb]
          rcases hle.1 hl with h | h
          · left
            rw [h]
            rfl
          · right
            rw [h]
            rfl
        step*
        simp only [specEnd, specErr]
        rw [hd, res_none _ _ _ _ _ (dead_cons _ _ _ (short_dead _ _ hq hlend) hB.not_nullable
          hB.classes)]
      · rename_i hl
        have n10 : (specSrc source).getD pos.val 0 ≠ 10 := by
          rw [← hb]
          intro h
          apply hl
          apply hle.2
          left
          scalar_tac
        have n13 : (specSrc source).getD pos.val 0 ≠ 13 := by
          rw [← hb]
          intro h
          apply hl
          apply hle.2
          right
          scalar_tac
        have hadv := skip_adv (bytes_of kind) quote.val _ hB (specSrc source) pos.val quote_at.val
          hlen hbq (fun h => absurd h n10) (fun h => absurd h n13)
        step with skip_character_eq source pos quote_at kind hlt as ⟨x, hx⟩
        rw [← hx] at hadv
        step as ⟨cf, hcf⟩
        rcases x with v | err
        · simp only [specEnd, Adv] at hadv
          obtain ⟨g1, g2, g3⟩ := hadv
          cases cf with
          | Continue val =>
            simp only [unbranch, core.result.Result.Ok.injEq] at hcf
            subst hcf
            apply WP.spec_mono (scan_single_loop_eq source quote_at kind quote v hq)
            intro r hr
            rw [hr, g3]
          | Break e =>
            cases e with
            | Ok x => exact nomatch x
            | Err e => simp [unbranch] at hcf
        · simp only [specEnd, Adv] at hadv
          cases cf with
          | Continue val => simp [unbranch] at hcf
          | Break e =>
            cases e with
            | Ok x => exact nomatch x
            | Err e =>
              simp only [unbranch, core.result.Result.Err.injEq] at hcf
              subst hcf
              simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, specEnd] using hadv
  next hge =>
    have hnil : (specSrc source).drop pos.val = [] :=
      lexer.name.specSrc_drop_end source pos.val (by scalar_tac)
    step*
    simp only [specEnd, specErr]
    rw [hnil, res_none _ _ _ _ _ (nil_dead _ hB.not_nullable)]
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

end seedbed_python.lexer.string
