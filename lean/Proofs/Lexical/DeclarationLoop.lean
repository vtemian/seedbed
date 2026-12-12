import Proofs.Lexical.DeclarationScan
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.parser

theorem coding_at_of_head (u : List Nat)
    (h : (starts "coding" u && (u.drop 6).head?.any (oneOf ":=")) = true) :
    coding_at u = if (u.drop (7 + ((u.drop 7).takeWhile (oneOf " \t")).length)).head?.any
        encoding_name_character then some (7 + ((u.drop 7).takeWhile (oneOf " \t")).length)
      else none := by
  unfold coding_at
  simp only [h, Bool.true_and]

theorem coding_at_of_not_head (u : List Nat)
    (h : (starts "coding" u && (u.drop 6).head?.any (oneOf ":=")) = false) :
    coding_at u = none := by
  unfold coding_at
  simp only [h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem scan_le (s : List Nat) (i : Nat) (P : Nat → Bool) (hi : i ≤ s.length) :
    i + ((s.drop i).takeWhile P).length ≤ s.length := by
  have h := (List.takeWhile_prefix P (l := s.drop i)).length_le
  rw [List.length_drop] at h
  scalar_tac

def codingF (s : List Nat) (p : Nat) : Option Nat := (coding_at (s.drop p)).map (p + ·)

theorem declared_name_loop_eq (source : Slice U8) (e pos : Usize) (he : e.val ≤ source.length)
    (hpe : pos.val ≤ e.val) :
    encoding.declared_name_loop source e pos ⦃ r => r.map pairVal =
      ((List.range' pos.val (e.val - pos.val)).findSome? (codingF (specSrc source))).map
        (namePair (specSrc source)) ⦄ := by
  have hsl := specSrc_length source
  unfold encoding.declared_name_loop
  split
  next hlt =>
    have hr : List.range' pos.val (e.val - pos.val) =
        pos.val :: List.range' (pos.val + 1) (e.val - (pos.val + 1)) := by
      rw [show e.val - pos.val = (e.val - (pos.val + 1)) + 1 by scalar_tac, List.range'_succ]
    rw [hr, List.findSome?_cons]
    step with at_coding_eq source pos (by scalar_tac) as ⟨b, hb⟩
    have hA := coding_head (specSrc source) pos.val
    split
    next hbt =>
      rw [hb, ← hA] at hbt
      have h7 : pos.val + 7 ≤ source.length := by
        have := lt_of_head_any _ _ _ (Bool.and_eq_true_iff.1 hbt).2
        rw [List.length_drop, hsl] at this
        scalar_tac
      have hk := coding_at_of_head _ hbt
      step as ⟨i, hi⟩
      step with scan_run_eq source i .SpaceOrTab (by scalar_tac) as ⟨bg, hbg⟩
      simp only [runP] at hbg
      have hbl := scan_le (specSrc source) i.val (oneOf " \t") (by scalar_tac)
      step with scan_run_eq source bg .EncodingName (by scalar_tac) as ⟨ne, hne⟩
      simp only [runP] at hne
      have d7 : (List.drop pos.val (specSrc source)).drop 7 = (specSrc source).drop i.val := by
        rw [List.drop_drop, hi]
      rw [d7] at hk
      have dk : (List.drop pos.val (specSrc source)).drop
          (7 + ((specSrc source).drop i.val |>.takeWhile (oneOf " \t")).length) =
          (specSrc source).drop bg.val := by
        rw [List.drop_drop, hbg, hi]
        congr 1
        scalar_tac
      rw [dk] at hk
      have hq : pos.val + (7 + ((specSrc source).drop i.val |>.takeWhile (oneOf " \t")).length) =
          bg.val := by scalar_tac
      split
      next hgt =>
        have hh : ((specSrc source).drop bg.val).head?.any encoding_name_character = true := by
          rw [← length_takeWhile_pos]
          scalar_tac
        simp only [WP.spec_ok, codingF, hk, hh, ↓reduceIte, Option.map_some, hq, pairVal,
          namePair, nameLen, hne]
      next hng =>
        have hh : ((specSrc source).drop bg.val).head?.any encoding_name_character = false := by
          cases hc : ((specSrc source).drop bg.val).head?.any encoding_name_character
          · rfl
          · rw [← length_takeWhile_pos] at hc
            scalar_tac
        step as ⟨pos1, hpos1⟩
        apply WP.spec_mono (declared_name_loop_eq source e pos1 he (by scalar_tac))
        intro r hr'
        rw [hr', codingF, hk, hh, hpos1]
        rfl
    next hbf =>
      have hn : coding_at ((specSrc source).drop pos.val) = none := by
        apply coding_at_of_not_head
        rw [hA, ← hb]
        simpa using hbf
      step as ⟨pos1, hpos1⟩
      apply WP.spec_mono (declared_name_loop_eq source e pos1 he (by scalar_tac))
      intro r hr'
      rw [hr', codingF, hn, hpos1]
      rfl
  next hge =>
    simp only [WP.spec_ok]
    rw [show e.val - pos.val = 0 by scalar_tac]
    rfl
termination_by e.val - pos.val
decreasing_by all_goals scalar_decr_tac

theorem head_line (u : List Nat) (n : Nat) (h : n < (line u).length) :
    ((line u).drop n).head? = (u.drop n).head? := by
  unfold line at h ⊢
  rw [drop_takeWhile_of _ _ _ (Nat.le_of_lt h)]
  have hpos : 0 < ((u.drop n).takeWhile (· != 10)).length := by
    rw [← drop_takeWhile_of _ _ _ (Nat.le_of_lt h), List.length_drop]
    scalar_tac
  generalize u.drop n = v at hpos ⊢
  cases v with
  | nil => rfl
  | cons a t =>
    cases ha : (a != 10)
    · simp [ha] at hpos
    · simp [ha]

theorem ws_le_line (w : List Nat) :
    (w.takeWhile whitespace).length ≤ (line w).length := by
  rw [← takeWhile_takeWhile_of _ _ not_nl_of_ws w]
  exact (List.takeWhile_prefix _).length_le

theorem line_ws (w : List Nat) : (line w).takeWhile whitespace = w.takeWhile whitespace :=
  takeWhile_takeWhile_of _ _ not_nl_of_ws w

theorem declared_name_eq (source : Slice U8) (start e : Usize) (hs : start.val ≤ source.length)
    (he : e.val = start.val + (line ((specSrc source).drop start.val)).length) :
    encoding.declared_name source start e ⦃ r => r.map pairVal =
      ((encoding_declaration (line ((specSrc source).drop start.val))).map (start.val + ·)).map
        (namePair (specSrc source)) ⦄ := by
  have hsl := specSrc_length source
  have hll : (line ((specSrc source).drop start.val)).length ≤ source.length - start.val := by
    have := (List.takeWhile_prefix (· != 10) (l := (specSrc source).drop start.val)).length_le
    rw [List.length_drop, hsl] at this
    exact this
  have hwl := ws_le_line ((specSrc source).drop start.val)
  unfold encoding.declared_name
  step with scan_run_eq source start .LineBlank hs as ⟨hash, hh⟩
  simp only [runP] at hh
  unfold encoding_declaration
  simp only [line_ws]
  split
  next hge =>
    have hd : (line ((specSrc source).drop start.val)).drop
        ((specSrc source).drop start.val |>.takeWhile whitespace).length = [] :=
      List.drop_eq_nil_of_le (by scalar_tac)
    simp [hd]
  next hlt =>
    have hlt' : ((specSrc source).drop start.val |>.takeWhile whitespace).length <
        (line ((specSrc source).drop start.val)).length := by scalar_tac
    have hhead := head_line _ _ hlt'
    rw [List.drop_drop] at hhead
    have hd := drop_cons_getD (specSrc source) hash.val (by scalar_tac)
    rw [show start.val + ((specSrc source).drop start.val |>.takeWhile whitespace).length = hash.val
      by scalar_tac, hd] at hhead
    step with index_getD as ⟨x, hx⟩
    rw [← hx] at hhead
    simp only [hhead, List.head?_cons]
    split
    next hne =>
      have hne' : x.val ≠ 35 := by
        intro h
        rw [bne_iff_ne] at hne
        exact hne (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp [hne']
    next heq =>
      have heq' : x.val = 35 := by simpa using heq
      step as ⟨pos, hpos⟩
      apply WP.spec_mono (declared_name_loop_eq source e pos (by scalar_tac) (by scalar_tac))
      intro r hr
      rw [hr]
      simp only [heq', beq_self_eq_true, ↓reduceIte]
      congr 1
      have e1 : e.val - pos.val = (line ((specSrc source).drop start.val)).length -
          (((specSrc source).drop start.val |>.takeWhile whitespace).length + 1) := by scalar_tac
      have e2 : pos.val = start.val +
          (((specSrc source).drop start.val |>.takeWhile whitespace).length + 1) := by scalar_tac
      rw [e1, e2]
      rw [findSome_skip _ _ _ hlt' (fun p hp => by simp [Nat.not_lt.2 hp])]
      rw [findSome_shift _ (codingF (specSrc source)) start.val _ _ (fun p h1 h2 => by
        have hp : p ≤ (line ((specSrc source).drop start.val)).length := by scalar_tac
        simp only [Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1, ↓reduceIte, codingF, line_drop _ _ hp,
          List.drop_drop, Option.map_map]
        congr 1
        funext y
        simp only [Function.comp_apply]
        scalar_tac)]

end Proofs.Lexical.Lines
