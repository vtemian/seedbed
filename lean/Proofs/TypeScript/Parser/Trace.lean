import Proofs.TypeScript.Lexical.Token
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace.Trace

def Valid (t : Trace) : Prop := t.live.val ≤ t.slots.val.length

def tokens (t : Trace) : List token.Token := t.slots.val.take t.live.val

theorem tokens_length {t : Trace} (h : Valid t) : (tokens t).length = t.live.val := by
  simp [tokens, Nat.min_eq_left h]

@[step]
theorem trace_empty_spec : empty ⦃ t => Valid t ∧ t.live.val = 0 ∧ tokens t = [] ⦄ := by
  simp [empty, Valid, tokens]

@[step]
theorem trace_checkpoint_spec (t : Trace) : checkpoint t ⦃ n => n = t.live ⦄ := by
  simp [checkpoint]

@[step]
theorem trace_rewind_spec (t : Trace) (p : Usize) (h : Valid t) :
    rewind t p ⦃ u => Valid u ∧ u.slots = t.slots ∧ u.live.val = min p.val t.live.val ∧
      tokens u = (tokens t).take p.val ⦄ := by
  unfold rewind
  split
  · have hl : p.val < t.live.val := by scalar_tac
    simp [Valid, tokens, List.take_take, Nat.min_eq_left hl.le, Nat.le_trans hl.le h]
  · have hl : t.live.val ≤ p.val := by scalar_tac
    simp [tokens, h, List.take_take, Nat.min_eq_right hl]

theorem rollback {saved t : Trace} (hs : Valid saved) (ht : Valid t)
    (hp : tokens saved <+: tokens t) :
    rewind t saved.live ⦃ u => Valid u ∧ u.live = saved.live ∧ tokens u = tokens saved ⦄ := by
  have hl := hp.length_le
  rw [tokens_length hs, tokens_length ht] at hl
  obtain ⟨suffix, he⟩ := hp
  apply WP.spec_mono (trace_rewind_spec t saved.live ht)
  rintro u ⟨hu, _, hi, hv⟩
  refine ⟨hu, UScalar.eq_of_val_eq (hi.trans (Nat.min_eq_left hl)), ?_⟩
  rw [hv, ← he, ← tokens_length hs, List.take_left]

@[step]
theorem trace_token_spec (t : Trace) (i : Usize) (h : Valid t) :
    token t i ⦃ r => r = (tokens t)[i.val]? ⦄ := by
  unfold token tokens
  rw [List.getElem?_take]
  split
  · have hl : i.val < t.live.val := by scalar_tac
    have hi := Nat.lt_of_lt_of_le hl h
    step as ⟨x, hx⟩
    rw [ite_eq_left hl, List.getElem?_eq_getElem hi, hx]
  · have hn : ¬ i.val < t.live.val := by scalar_tac
    simp [hn]

@[step]
theorem trace_push_spec (t : Trace) (x : token.Token) (h : Valid t) :
    push t x ⦃ r t' =>
      (r = .Err .TooLarge ∧ t' = t ∧ t.live.val = Usize.max) ∨
      (r = .Ok () ∧ Valid t' ∧ t'.live.val = t.live.val + 1 ∧ tokens t' = tokens t ++ [x]) ⦄ := by
  unfold push
  split
  next hmax =>
    simp only [WP.spec_ok]
    exact Or.inl ⟨rfl, rfl, by simp [hmax, core.num.Usize.MAX]⟩
  next hne =>
    have hroom : t.live.val < Usize.max := by
      have hlt : t.live.val ≠ Usize.max := by
        intro he
        exact hne (UScalar.eq_of_val_eq (by simp [he, core.num.Usize.MAX]))
      scalar_tac
    unfold Valid at h
    dsimp only
    split
    next hlt =>
      step as ⟨p, hp, hback⟩
      rcases p with ⟨_, back⟩
      simp only at hback
      subst hback
      step as ⟨i, hi⟩
      refine Or.inr ⟨?_, hi, ?_⟩
      · simp [Valid]
        scalar_tac
      · simp only [tokens, hi, alloc.vec.Vec.set_val_eq]
        rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _),
          List.getElem?_set_self (by scalar_tac)]
        rfl
    next hge =>
      have he : t.live.val = t.slots.val.length := by scalar_tac
      step as ⟨slots, hs⟩
      step as ⟨i, hi⟩
      exact Or.inr ⟨by simp [Valid, hs, hi, he], hi, by simp [tokens, hs, hi, he]⟩

end seedbed_typescript.trace.Trace
