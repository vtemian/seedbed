import Proofs.Lexical.LineBlanks
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re Proofs.Lexical.Strings Proofs.Lexical.Middles
open seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv depth_stack)

theorem line_end_of (b : U8) (a : Nat) (hb : b.val = a) :
    (b = 10#u8 ∨ b = 13#u8) ↔ line_end a = true := by
  rw [line_end_eq, u8_eq_iff, u8_eq_iff, hb]
  simp

private theorem comment_span_eq (source : Slice U8) (start stop : Nat)
    (hle : start ≤ stop) (hstop : stop ≤ source.length)
    (hs : cursor.CommentSpan source start stop) :
    start + (((specSrc source).drop start).takeWhile fun b => !line_end b).length =
      stop + (((specSrc source).drop stop).takeWhile fun b => !line_end b).length := by
  rcases Nat.eq_or_lt_of_le hle with he | hlt
  · rw [he]
  have hi : start < source.val.length := by scalar_tac
  have hb := hs start hi (Nat.le_refl _) hlt
  rw [lexer.string.byte_getD source start hi] at hb
  have hp : start < (specSrc source).length := by rw [specSrc_length]; exact hi
  have hl : line_end ((specSrc source).getD start 0) = false := by
    generalize (specSrc source).getD start 0 = byte at hb ⊢
    simp [line_end_eq, hb.1, hb.2]
  rw [drop_cons_getD _ _ hp, List.takeWhile_cons_of_pos (by simp only [hl, Bool.not_false]),
    List.length_cons]
  rw [← comment_span_eq source (start + 1) stop hlt hstop
    (fun i hi hlow hhigh => hs i hi (by scalar_tac) hhigh)]
  scalar_tac
termination_by stop - start
decreasing_by scalar_decr_tac

theorem scan_comment_loop_eq (source : Slice U8) (pos : Usize) :
    cursor.scan_comment_loop source pos ⦃ r =>
      r.val = pos.val + (((specSrc source).drop pos.val).takeWhile fun b => !line_end b).length ⦄ := by
  unfold cursor.scan_comment_loop
  dsimp only
  split
  next hlt =>
    have hlt' : pos.val < (specSrc source).length := by rw [specSrc_length]; exact hlt
    rw [drop_cons_getD _ _ hlt']
    step with index_getD source pos hlt as ⟨b, hb⟩
    step with cursor.is_line_end_val as ⟨c, hc⟩
    generalize (specSrc source).getD pos.val 0 = a at hb ⊢
    have hc' : c = line_end a := Bool.eq_iff_iff.2 (hc.trans (line_end_of b a hb))
    subst hc'
    split
    next hc1 =>
      simp only [WP.spec_ok]
      rw [List.takeWhile_cons_of_neg (by simp only [hc1, Bool.not_true]; decide)]
      rfl
    next hc1 =>
      have hl : line_end a = false := by simpa using hc1
      step as ⟨p1, hp1⟩
      apply WP.spec_mono (scan_comment_loop_eq source p1)
      intro r hr
      rw [hr, List.takeWhile_cons_of_pos (by simp only [hl, Bool.not_false]), List.length_cons]
      scalar_tac
  next hlt =>
    simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by rw [specSrc_length]; scalar_tac)]
    rfl
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem comments_eq : comments = seq (char (is '#')) (star (char fun b => !line_end b)) := by
  unfold comments
  rw [lit_one "#" '#' (by decide)]
  rfl

theorem comments_at (s : List Nat) (i : Nat) (h : s.getD i 0 = 35) :
    comments.longest (s.drop i) =
      some (((s.drop (i + 1)).takeWhile fun b => !line_end b).length + 1) := by
  have g : i < s.length := lt_of_getD_ne s i (by rw [h]; decide)
  rw [drop_cons_getD s i g, h, comments_eq, longest_seq_char_cons, longest_star_char]
  rfl

theorem lex_comment_eq (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hi : IndentInv state) (hroom : state.tokens.val.length < Usize.max)
    (hc : (specSrc source).getD state.pos.val 0 = 35) :
    lex_comment source state ⦃ st =>
      Steps (.Ok st) (.ok (comment (specSrc source) (abs state))) ⦄ := by
  have hp : state.pos.val < source.length := name.lt_of_getD source _ (by rw [hc]; decide)
  have hstop := comments_at (specSrc source) state.pos.val hc
  unfold lex_comment push cursor.scan_comment
  step as ⟨i, hi1⟩
  step with cursor.comment_prefix_spec source i (by scalar_tac) as ⟨pos, hl, hb, span⟩
  step with scan_comment_loop_eq source pos as ⟨e, he⟩
  step as ⟨v, hv⟩
  have hi1' : i.val = state.pos.val + 1 := by scalar_tac
  rw [← comment_span_eq source i.val pos.val hl hb span, hi1'] at he
  simp only [Steps]
  refine ⟨?_, hs, hi⟩
  simp only [abs, comment, hstop, Option.getD_some, State.mk.injEq]
  refine ⟨by rw [he]; scalar_tac, by trivial, by trivial, by trivial, by trivial, ?_⟩
  simp only [specPacked, hv, List.map_append, List.map_cons, List.map_nil, specTok, he]
  congr 3
  scalar_tac

theorem newline_stop (s : List Nat) (i : Nat) (h : line_end (s.getD i 0) = true) :
    (newline.longest (s.drop i)).getD 1 = (newline.longest (s.drop i)).getD 0 := by
  rw [newline_at]
  rw [line_end_eq] at h
  generalize s.getD i 0 = a at h ⊢
  generalize s.getD (i + 1) 0 = b
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  by_cases h1 : a = 13 ∧ b = 10
  · simp only [h1, and_self, ↓reduceIte, Option.getD_some]
  · simp only [h1, h, ↓reduceIte, Option.getD_some]

theorem logical_eq (state : Lexer compact) (hs : StackInv state) :
    logical_lines (stack state) state.line_has_token =
      if state.depth.val = 0 ∧ state.line_has_token = true then .Newline
      else .NonLogicalNewline := by
  simp only [logical_lines, implicit_joining, depth_stack state hs]
  by_cases h : state.depth.val = 0 <;> cases h2 : state.line_has_token <;> simp [h]

theorem lex_newline_eq (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hi : IndentInv state) (hroom : state.tokens.val.length < Usize.max)
    (hl : line_end ((specSrc source).getD state.pos.val 0) = true) :
    lex_newline source state ⦃ st =>
      Steps (.Ok st) (.ok (newline_token (specSrc source) (abs state))) ⦄ := by
  have hp : state.pos.val < source.length := by
    have g := lt_of_getD_ne (specSrc source) state.pos.val (fun h => by
      rw [h] at hl
      exact absurd hl (by decide))
    rwa [specSrc_length] at g
  have hroom2 := newline_room (specSrc source) state.pos.val (by rw [specSrc_length]; scalar_tac)
  rw [specSrc_length] at hroom2
  have hst := newline_stop (specSrc source) state.pos.val hl
  have hk := logical_eq state hs
  unfold lex_newline push
  step with line_end_width_eq as ⟨w, hw⟩
  step as ⟨e, he⟩
  split
  all_goals (try split)
  all_goals
    step as ⟨v, hv⟩
    simp only [Steps]
    refine ⟨?_, hs, hi⟩
    simp only [abs, newline_token, hst, ← hw, State.mk.injEq]
    refine ⟨by rw [he], by trivial, by trivial, by trivial, by trivial, ?_⟩
    simp only [specPacked, hv, List.map_append, List.map_cons, List.map_nil, specTok, he, hk]
    simp_all

theorem blank_past (s : List Nat) (i : Nat) (h : s.length ≤ i) : blank_lines s i = true := by
  unfold blank_lines
  rw [List.drop_eq_nil_of_le h]

theorem blank_at (s : List Nat) (i : Nat) (h : i < s.length) :
    blank_lines s i = (line_end (s.getD i 0) || s.getD i 0 == 35) := by
  unfold blank_lines
  rw [drop_cons_getD s i h]
  rfl

end Proofs.Lexical.Lines
