import Proofs.Lexical.DeclarationName
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.parser

theorem dropWhile_eq_drop (P : Nat → Bool) (l : List Nat) :
    l.dropWhile P = l.drop (l.takeWhile P).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : P a <;> simp [hp, ih]

theorem blank_or_comment_eq (source : Slice U8) (start : Usize) (hs : start.val ≤ source.length) :
    encoding.blank_or_comment source start ⦃ b =>
      b = comment_only_line (line ((specSrc source).drop start.val)) ⦄ := by
  have hsl := specSrc_length source
  have hwl := ws_le_line ((specSrc source).drop start.val)
  unfold encoding.blank_or_comment
  step with scan_run_eq source start .LineBlank hs as ⟨pos, hp⟩
  simp only [runP] at hp
  step with name.byte_at_getD as ⟨byte, hbyte⟩
  have hdw : (line ((specSrc source).drop start.val)).dropWhile whitespace =
      ((specSrc source).drop pos.val).takeWhile (· != 10) := by
    rw [dropWhile_eq_drop, line_ws, line, drop_takeWhile_of _ _ _ hwl, List.drop_drop, ← hp]
  unfold comment_only_line
  rw [hdw]
  split
  next hge =>
    simp only [WP.spec_ok]
    rw [name.specSrc_drop_end source pos.val (by scalar_tac)]
    rfl
  next hlt =>
    rw [drop_cons_getD _ pos.val (by scalar_tac), ← hbyte, List.takeWhile_cons]
    simp only [u8_eq_iff]
    by_cases h10 : byte.val = 10
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all [is]

theorem second_line_name_eq (source : Slice U8) (start first_end : Usize)
    (hs : start.val ≤ source.length)
    (hf : first_end.val = start.val + (line ((specSrc source).drop start.val)).length) :
    encoding.second_line_name source start first_end ⦃ r => r.map pairVal =
      if comment_only_line (line ((specSrc source).drop start.val)) &&
          decide ((line ((specSrc source).drop start.val)).length <
            ((specSrc source).drop start.val).length) then
        ((encoding_declaration (line (((specSrc source).drop start.val).drop
          ((line ((specSrc source).drop start.val)).length + 1)))).map
          (start.val + (line ((specSrc source).drop start.val)).length + 1 + ·)).map
          (namePair (specSrc source))
      else none ⦄ := by
  have hsl := specSrc_length source
  unfold encoding.second_line_name
  step with blank_or_comment_eq source start hs as ⟨b, hb⟩
  split
  next hbt =>
    rw [hb] at hbt
    split
    next hge =>
      simp only [WP.spec_ok]
      have hn : ¬ (line ((specSrc source).drop start.val)).length <
          ((specSrc source).drop start.val).length := by
        rw [List.length_drop, hsl]
        scalar_tac
      rw [show decide ((line ((specSrc source).drop start.val)).length <
          ((specSrc source).drop start.val).length) = false from decide_eq_false hn]
      simp
    next hlt =>
      have hl : (line ((specSrc source).drop start.val)).length <
          ((specSrc source).drop start.val).length := by
        rw [List.length_drop, hsl]
        scalar_tac
      step as ⟨second, hsec⟩
      step with scan_run_eq source second .LineText (by scalar_tac) as ⟨se, hse⟩
      simp only [runP] at hse
      have hw : ((specSrc source).drop start.val).drop
          ((line ((specSrc source).drop start.val)).length + 1) = (specSrc source).drop second.val := by
        rw [List.drop_drop]
        congr 1
        scalar_tac
      apply WP.spec_mono (declared_name_eq source second se (by scalar_tac) (by rw [hse]; rfl))
      intro r hr
      rw [hr, hw]
      simp only [hbt, hl, decide_true, Bool.and_self, ↓reduceIte]
      congr 2
      funext y
      scalar_tac
  next hbf =>
    simp only [WP.spec_ok]
    have hc : comment_only_line (line ((specSrc source).drop start.val)) = false := by
      rw [← hb]
      simpa using hbf
    simp [hc]

theorem coding_at_lt (w : List Nat) (k : Nat) (h : coding_at w = some k) : k < w.length := by
  unfold coding_at at h
  dsimp only at h
  split at h
  next hc =>
    simp only [Option.some.injEq] at h
    subst h
    exact lt_of_head_any _ _ _ (Bool.and_eq_true_iff.1 hc).2
  next => cases h

theorem encoding_declaration_lt (l : List Nat) (k : Nat) (h : encoding_declaration l = some k) :
    k < l.length := by
  unfold encoding_declaration at h
  dsimp only at h
  split at h
  next =>
    obtain ⟨p, hp, hf⟩ := List.exists_of_findSome?_eq_some h
    rw [List.mem_range] at hp
    split at hf
    next =>
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hf
      have := coding_at_lt _ _ hk'
      rw [List.length_drop] at this
      scalar_tac
    next => cases hf
  next => cases h

theorem text_start_le (s : List Nat) : text_start s ≤ s.length := by
  unfold text_start
  split
  next h =>
    exact (List.isPrefixOf_iff_prefix.1 h).length_le
  next => exact Nat.zero_le _

theorem declaration_at_le (s : List Nat) (k : Nat) (h : declaration_at s = some k) :
    k ≤ s.length := by
  have ht := text_start_le s
  unfold declaration_at at h
  simp only at h
  have hl1 := (List.takeWhile_prefix (· != 10) (l := s.drop (text_start s))).length_le
  split at h
  next k1 hk1 =>
    simp only [Option.some.injEq] at h
    have := encoding_declaration_lt _ _ hk1
    rw [List.length_drop] at hl1
    scalar_tac
  next =>
    split at h
    next hc =>
      obtain ⟨k2, hk2, rfl⟩ := Option.map_eq_some_iff.1 h
      have h2 := encoding_declaration_lt _ _ hk2
      have hl2 := (List.takeWhile_prefix (· != 10) (l := (s.drop (text_start s)).drop
        (((s.drop (text_start s)).takeWhile (· != 10)).length + 1))).length_le
      simp only [List.length_drop] at hl1 hl2
      scalar_tac
    next => cases h

def nameCheck (s : List Nat) (marked : Bool) : Option Nat → Option LexError
  | some p =>
    if normal_utf_8.accepts (declared s p) || !marked && utf8_alias.accepts (declared s p) then none
    else some (.UnsupportedEncoding p)
  | none => none

theorem check_found_eq (source : Slice U8) (marked : Bool) (o : Option (Usize × Usize))
    (q : Option Nat) (h : o.map pairVal = q.map (namePair (specSrc source)))
    (hq : ∀ k, q = some k → k ≤ source.length) :
    (match o with
      | none => ok (core.result.Result.Ok ())
      | some p =>
        let (begin, e) := p
        encoding.check_name source begin e marked) ⦃ r => specCheck r =
      nameCheck (specSrc source) marked q ⦄ := by
  rcases o with _ | ⟨b, e⟩ <;> rcases q with _ | k
  · simp [specCheck, nameCheck]
  · simp at h
  · simp at h
  · simp only [Option.map_some, Option.some.injEq, pairVal, namePair, Prod.mk.injEq] at h
    obtain ⟨hb, he⟩ := h
    have hk := hq k rfl
    apply WP.spec_mono (check_name_eq source b e marked (by scalar_tac) (by rw [he, hb]; rfl))
    intro r hr
    rw [hr, hb]
    rfl

theorem check_declaration_eq (source : Slice U8) (start : Usize) (marked : Bool)
    (hs : start.val = text_start (specSrc source))
    (hm : marked = (text_start (specSrc source) != 0)) :
    encoding.check_declaration source start marked ⦃ r =>
      specCheck r = encodings (specSrc source) ⦄ := by
  have hsl := specSrc_length source
  have hst : start.val ≤ source.length := by rw [hs, ← hsl]; exact text_start_le _
  have hdl : ∀ k, declaration_at (specSrc source) = some k → k ≤ source.length :=
    fun k h => hsl ▸ declaration_at_le _ k h
  have henc : encodings (specSrc source) =
      nameCheck (specSrc source) marked (declaration_at (specSrc source)) := by
    unfold encodings nameCheck utf_8_declared declared
    subst hm
    cases declaration_at (specSrc source) <;> simp [bne]
  rw [henc]
  unfold encoding.check_declaration
  step with scan_run_eq source start .LineText hst as ⟨fe, hfe⟩
  simp only [runP] at hfe
  step with declared_name_eq source start fe hst hfe as ⟨o, ho⟩
  have hda_some : ∀ k, encoding_declaration (line ((specSrc source).drop start.val)) = some k →
      declaration_at (specSrc source) = some (start.val + k) := by
    intro k hk
    unfold line at hk
    unfold declaration_at
    rw [← hs]
    dsimp only
    rw [hk]
  have hda_none : encoding_declaration (line ((specSrc source).drop start.val)) = none →
      declaration_at (specSrc source) =
        if comment_only_line (line ((specSrc source).drop start.val)) &&
            decide ((line ((specSrc source).drop start.val)).length <
              ((specSrc source).drop start.val).length) then
          (encoding_declaration (line (((specSrc source).drop start.val).drop
            ((line ((specSrc source).drop start.val)).length + 1)))).map
            (start.val + (line ((specSrc source).drop start.val)).length + 1 + ·)
        else none := by
    intro hk
    unfold line at hk
    unfold declaration_at
    rw [← hs]
    dsimp only
    rw [hk]
    rfl
  rcases o with _ | ⟨b, e⟩
  · step with second_line_name_eq source start fe hst hfe as ⟨o2, ho2⟩
    apply check_found_eq source marked o2 _ _ hdl
    cases hd : encoding_declaration (line ((specSrc source).drop start.val)) with
    | none =>
      rw [ho2, hda_none hd]
      split_ifs <;> rfl
    | some k =>
      rw [hd] at ho
      cases ho
  · simp only [Std.bind_ok]
    apply check_found_eq source marked (some (b, e)) _ _ hdl
    cases hd : encoding_declaration (line ((specSrc source).drop start.val)) with
    | none =>
      rw [hd] at ho
      cases ho
    | some k =>
      rw [ho, hd, hda_some k hd]
      rfl

end Proofs.Lexical.Lines
