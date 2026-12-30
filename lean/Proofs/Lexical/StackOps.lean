import Proofs.Lexical.StackMap
import Proofs.LexerResult
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles

theorem live_succ {α : Type} (l : List α) (m : Nat) (h : m < l.length) :
    (l.take (m + 1)).reverse = l[m] :: (l.take m).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp

theorem take_set_rev {α : Type} (l : List α) (c : α) (n : Nat) (h : n < l.length) :
    ((l.set n c).take (n + 1)).reverse = c :: (l.take n).reverse := by
  rw [live_succ _ _ (by simpa using h), List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]

theorem take_push_rev {α : Type} (l : List α) (c : α) (n : Nat) (h : n = l.length) :
    ((l ++ [c]).take (n + 1)).reverse = c :: (l.take n).reverse := by
  subst h
  simp

theorem top_eq (state : Lexer compact) (hl : state.context_levels.val ≤ state.contexts.val.length) :
    top state ⦃ o => o = (live state).head? ⦄ := by
  unfold top live
  dsimp only
  split
  · next h =>
    simp [h]
  · next h =>
    split
    · scalar_tac
    · step as ⟨i, hi⟩
      step as ⟨c, hc⟩
      have hm : i.val < state.contexts.val.length := by scalar_tac
      have he : state.context_levels.val = i.val + 1 := by scalar_tac
      rw [he, live_succ _ _ hm]
      simp [hc]

theorem save_context_eq (state : Lexer compact) (c : Context)
    (hl : state.context_levels.val ≤ state.contexts.val.length) (hm : state.context_levels.val < 149) :
    save_context state c ⦃ st => ∃ (v : alloc.vec.Vec Context) (l : Usize),
      st = { state with contexts := v, context_levels := l } ∧ l.val ≤ v.val.length ∧
      l.val = state.context_levels.val + 1 ∧ (v.val.take l.val).reverse = c :: live state ⦄ := by
  unfold save_context
  dsimp only
  split
  · next h =>
    step as ⟨x, hx, hback⟩
    rcases x with ⟨x1, back⟩
    simp only at hx hback
    subst hback
    step as ⟨l, hl'⟩
    refine ⟨_, l, rfl, ?_, hl', ?_⟩
    · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      scalar_tac
    · have hlt : state.context_levels.val < (state.contexts.set state.context_levels c).val.length := by
        simp only [alloc.vec.Vec.set_val_eq, List.length_set]
        scalar_tac
      rw [hl']
      simp only [alloc.vec.Vec.set_val_eq]
      exact take_set_rev _ _ _ (by scalar_tac)
  · next h =>
    step as ⟨v, hv⟩
    step as ⟨l, hl'⟩
    have he : state.context_levels.val = state.contexts.val.length := by scalar_tac
    refine ⟨v, l, rfl, ?_, hl', ?_⟩
    · rw [hv]
      simp only [List.length_append, List.length_singleton]
      scalar_tac
    · have hlt : state.context_levels.val < v.val.length := by
        rw [hv]
        simp only [List.length_append, List.length_singleton]
        scalar_tac
      rw [hl', hv]
      exact take_push_rev _ _ _ he

theorem replace_top_eq (state : Lexer compact) (c : Context)
    (hl : state.context_levels.val ≤ state.contexts.val.length) (h0 : 0 < state.context_levels.val) :
    replace_top state c ⦃ st => ∃ v : alloc.vec.Vec Context, st = { state with contexts := v } ∧
      state.context_levels.val ≤ v.val.length ∧
      (v.val.take state.context_levels.val).reverse = c :: (live state).tail ⦄ := by
  unfold replace_top
  dsimp only
  split
  · split
    · step as ⟨i, hi⟩
      step as ⟨x, back, hx, hback⟩
      subst hback
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
        scalar_tac
      · have hm : i.val < state.contexts.val.length := by scalar_tac
        have he : state.context_levels.val = i.val + 1 := by scalar_tac
        have hm' : i.val < (state.contexts.set i c).val.length := by
          simp only [alloc.vec.Vec.set_val_eq, List.length_set]
          exact hm
        rw [he, live, he, live_succ _ _ hm]
        simp only [alloc.vec.Vec.set_val_eq, List.tail_cons]
        exact take_set_rev _ _ _ hm
    · scalar_tac
  · scalar_tac

theorem drop_context_eq (state : Lexer compact) (h0 : 0 < state.context_levels.val)
    (hl : state.context_levels.val ≤ state.contexts.val.length) :
    drop_context state ⦃ st => ∃ l : Usize, st = { state with context_levels := l } ∧
      l.val + 1 = state.context_levels.val ∧
      (state.contexts.val.take l.val).reverse = (live state).tail ⦄ := by
  unfold drop_context
  split
  · step as ⟨l, hl'⟩
    refine ⟨l, rfl, by scalar_tac, ?_⟩
    have hm0 : l.val < state.context_levels.val := by scalar_tac
    have he : state.context_levels.val = l.val + 1 := by scalar_tac
    have hm : l.val < state.contexts.val.length := Nat.lt_of_lt_of_le hm0 hl
    rw [live, he, live_succ state.contexts.val l.val hm]
    rfl
  · scalar_tac

theorem emit_eq (state : Lexer compact) (kind : Spec.TokenKind) (e : Usize)
    (hroom : state.tokens.val.length < Usize.max) :
    emit state kind e ⦃ st => Emitted state st ⟨kind, state.pos.val, e.val⟩ ∧
      st.depth = state.depth ∧ st.brackets = state.brackets ∧ st.contexts = state.contexts ∧
      st.context_levels = state.context_levels ⦄ := by
  unfold Emitted emit push
  step as ⟨v, hv⟩
  exact hv

def Opened (state : Lexer compact) (kind : Spec.TokenKind) (closing : U8) :
    core.result.Result (Lexer compact) error.LexError → Prop
  | .Ok st => state.depth.val < 200 ∧ st.depth.val = state.depth.val + 1 ∧
      st.depth.val ≤ st.brackets.val.length ∧
      st.brackets.val.take st.depth.val = state.brackets.val.take state.depth.val ++ [closing] ∧
      st.contexts = state.contexts ∧ st.context_levels = state.context_levels ∧
      Emitted state st ⟨kind, state.pos.val, state.pos.val + 1⟩
  | .Err e => 200 ≤ state.depth.val ∧ e = .TooManyNestedBrackets state.pos

theorem open_raw (state : Lexer compact) (kind : Spec.TokenKind) (closing : U8)
    (hd : state.depth.val ≤ state.brackets.val.length)
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    «open» state kind closing ⦃ r => Opened state kind closing (afterLex r) ⦄ := by
  unfold «open»
  split
  · next h =>
    simp only [WP.spec_ok, afterLex, Opened]
    simp [MAX_BRACKETS] at h
    scalar_tac
  · next hmax =>
    have hm : state.depth.val < 200 := by
      simp [MAX_BRACKETS] at hmax
      scalar_tac
    dsimp only
    split
    · next hlt =>
      step as ⟨x, hx, hback⟩
      rcases x with ⟨x1, back⟩
      simp only at hx hback
      subst hback
      step as ⟨d, hd'⟩
      step as ⟨e, he⟩
      step with emit_eq { state with depth := d, brackets := _ } kind e hroom as ⟨st, hE, g1, g2, g3, g4⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hE
      refine ⟨hm, by rw [g1]; exact hd', ?_, ?_, g3, g4, ⟨h1, ?_, h3, h4, h5, h6, h7, h8⟩⟩
      · rw [g1, g2]
        simp only [alloc.vec.Vec.set_val_eq, List.length_set]
        scalar_tac
      · rw [g1, g2, hd']
        simp only [alloc.vec.Vec.set_val_eq]
        rw [List.take_add_one, List.getElem?_set_self (by scalar_tac), List.take_set_of_le (Nat.le_refl _)]
        rfl
      · rw [← h2, he]
    · next hge =>
      step as ⟨v, hv⟩
      step as ⟨d, hd'⟩
      step as ⟨e, he⟩
      step with emit_eq { state with depth := d, brackets := _ } kind e hroom as ⟨st, hE, g1, g2, g3, g4⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hE
      have heq : state.depth.val = state.brackets.val.length := by scalar_tac
      refine ⟨hm, by rw [g1]; exact hd', ?_, ?_, g3, g4, ⟨h1, ?_, h3, h4, h5, h6, h7, h8⟩⟩
      · rw [g1, g2, hv]
        simp only [List.length_append, List.length_singleton]
        scalar_tac
      · rw [g1, g2, hv, hd', heq]
        simp
      · rw [← h2, he]

def Closed (state : Lexer compact) (kind : Spec.TokenKind) (closing : U8) :
    core.result.Result (Lexer compact) error.LexError → Prop
  | .Ok st => ∃ pre, state.brackets.val.take state.depth.val = pre ++ [closing] ∧
      st.brackets.val.take st.depth.val = pre ∧ st.depth.val + 1 = state.depth.val ∧
      st.brackets = state.brackets ∧
      st.contexts = state.contexts ∧ st.context_levels = state.context_levels ∧
      Emitted state st ⟨kind, state.pos.val, state.pos.val + 1⟩
  | .Err e => (∀ pre x, state.brackets.val.take state.depth.val = pre ++ [x] → x ≠ closing) ∧
      e = .UnmatchedBracket state.pos

theorem take_last (l : List U8) (d : Nat) (h0 : 0 < d) (h : d ≤ l.length) :
    l.take d = l.take (d - 1) ++ [l[d - 1]] := by
  have he : d = (d - 1) + 1 := by scalar_tac
  conv => lhs; rw [he]
  have hm : d - 1 < l.length := Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) h
  rw [List.take_add_one, List.getElem?_eq_getElem hm]
  rfl

theorem closes_last_open_eq (state : Lexer compact) (closing : U8)
    (hd : state.depth.val ≤ state.brackets.val.length) :
    closes_last_open state closing ⦃ b => b = true ↔
      ∃ pre, state.brackets.val.take state.depth.val = pre ++ [closing] ⦄ := by
  unfold closes_last_open
  dsimp only
  split
  · next h =>
    simp only [WP.spec_ok]
    constructor
    · intro hf
      cases hf
    · rintro ⟨pre, hp⟩
      have hl := congrArg List.length hp
      have hz : state.depth.val = 0 := by scalar_tac
      rw [hz] at hl
      simp at hl
  · next h =>
    split
    · scalar_tac
    · step as ⟨i, hi⟩
      step as ⟨c, hc⟩
      have h0 : 0 < state.depth.val := by scalar_tac
      have hi' : i.val = state.depth.val - 1 := by scalar_tac
      have ht := take_last state.brackets.val state.depth.val h0 hd
      have hce : c = state.brackets.val[state.depth.val - 1] := by
        rw [hc]
        simp only [hi']
      rw [ht, hce]
      simp only [decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨_, rfl⟩
      · rintro ⟨pre, hp⟩
        have hh := (List.append_inj' hp rfl).2
        simpa using hh

theorem close_raw (state : Lexer compact) (kind : Spec.TokenKind) (closing : U8)
    (hd : state.depth.val ≤ state.brackets.val.length)
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val < Usize.max) :
    close state kind closing ⦃ r => Closed state kind closing (afterLex r) ⦄ := by
  unfold close
  step with closes_last_open_eq state closing hd as ⟨b, hb⟩
  split
  · next htrue =>
    obtain ⟨pre, hpre⟩ := hb.1 htrue
    have hl := congrArg List.length hpre
    simp only [List.length_take, List.length_append, List.length_singleton] at hl
    step as ⟨d, hd'⟩
    step as ⟨e, he⟩
    step with emit_eq { state with depth := d } kind e hroom as ⟨st, hE, g1, g2, g3, g4⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hE
    refine ⟨pre, hpre, ?_, by rw [g1]; scalar_tac, g2, g3, g4, ⟨h1, ?_, h3, h4, h5, h6, h7, h8⟩⟩
    · rw [g1, g2]
      show state.brackets.val.take d.val = pre
      have hd2 : d.val = state.depth.val - 1 := by scalar_tac
      have h0 : 0 < state.depth.val := by scalar_tac
      rw [hd2]
      rw [take_last state.brackets.val state.depth.val h0 hd] at hpre
      exact (List.append_inj' hpre rfl).1
    · rw [← h2, he]
  · next hf =>
    simp only [WP.spec_ok, afterLex, Closed, and_true]
    intro pre x hp hx
    subst hx
    exact hf (hb.2 ⟨pre, hp⟩)

end Proofs.Lexical.Stacks
