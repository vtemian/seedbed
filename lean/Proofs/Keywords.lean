import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.keywords

@[step]
theorem word_is_loop_spec (source word : Slice U8) (start index : Usize)
    (h : start.val + word.length ≤ source.length) (hi : index.val ≤ word.length) :
    word_is_loop source start word index ⦃ _ => True ⦄ := by
  unfold word_is_loop
  dsimp only
  split
  next hlt =>
    step as ⟨i1, hi1⟩
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    split
    · simp
    · step as ⟨index1, hindex1⟩
      exact word_is_loop_spec source word start index1 h (by scalar_tac)
  next hge =>
    simp
termination_by word.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem word_is_spec (source word : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    word_is source start e word ⦃ _ => True ⦄ := by
  unfold word_is
  step as ⟨i, hi⟩
  split
  · simp
  · next heq =>
    have hw : i.val = word.length := by simpa using heq
    exact word_is_loop_spec source word start 0#usize (by scalar_tac) (by simp)

@[step]
theorem one_spec (source word : Slice U8) (start e : Usize) (kind : token.TokenKind)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    one source start e word kind ⦃ _ => True ⦄ := by
  unfold one
  step*

@[step]
theorem keyword_a_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_a source start e ⦃ _ => True ⦄ := by
  unfold keyword_a
  step*

@[step]
theorem keyword_c_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_c source start e ⦃ _ => True ⦄ := by
  unfold keyword_c
  step*

@[step]
theorem keyword_d_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_d source start e ⦃ _ => True ⦄ := by
  unfold keyword_d
  step*

@[step]
theorem keyword_e_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_e source start e ⦃ _ => True ⦄ := by
  unfold keyword_e
  step*

@[step]
theorem keyword_f_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_f source start e ⦃ _ => True ⦄ := by
  unfold keyword_f
  step*

@[step]
theorem keyword_i_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_i source start e ⦃ _ => True ⦄ := by
  unfold keyword_i
  step*

@[step]
theorem keyword_n_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_n source start e ⦃ _ => True ⦄ := by
  unfold keyword_n
  step*

@[step]
theorem keyword_r_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_r source start e ⦃ _ => True ⦄ := by
  unfold keyword_r
  step*

@[step]
theorem keyword_w_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ e.val) (h2 : e.val ≤ source.length) :
    keyword_w source start e ⦃ _ => True ⦄ := by
  unfold keyword_w
  step*

@[step]
theorem keyword_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val < e.val) (h2 : e.val ≤ source.length) :
    keyword source start e ⦃ _ => True ⦄ := by
  unfold keyword
  step as ⟨len, hlen⟩
  split
  case isFalse => simp
  split
  case isFalse => simp
  simp only [bind_ok, ↓reduceIte]
  step as ⟨b, hb⟩
  split
  all_goals step*

end seedbed_python.lexer.keywords
