import Proofs.Parser.FstringEnclosing
import Proofs.Parser.CachedArgument
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

private theorem has_wide_format_loop_spec (tokens : Slice token.Token) (stop i : Usize)
    (hi : i.val ≤ tokens.length) :
    string.has_wide_format_loop tokens stop i ⦃ _ => True ⦄ := by
  unfold string.has_wide_format_loop
  auto_str
termination_by i.val
decreasing_by scalar_decr_tac

private theorem has_wide_format_spec (tokens : Slice token.Token) (pos : Usize) :
    string.has_wide_format tokens pos ⦃ _ => True ⦄ := by
  unfold string.has_wide_format
  split
  · simp
  · dsimp only
    split
    · simp
    · step as ⟨stop, hstop⟩
      exact has_wide_format_loop_spec tokens stop pos (by scalar_tac)

private def rawDepth (ts : List Spec.Tok) (i : Nat) (src : List Nat) (d : Nat) : Bool :=
  Spec.enclosingRawLoop src ts (i + 1) i d

private def Opener (ts : List Spec.Tok) (i top : Nat) : Prop :=
  top ≤ i ∧ ∀ src d, rawDepth ts i src d =
    if top = 0 then false
    else if d = 0 then Spec.prefixHas src (Spec.tokSpan ts (top - 1)) 114 82
    else rawDepth ts (top - 1) src (d - 1)

private def Indexed (ts : List Spec.Tok) (xs : List Usize) : Prop :=
  ∀ i (h : i < xs.length), Opener ts i xs[i].val

private theorem Indexed.push {ts : List Spec.Tok} {xs : List Usize} (h : Indexed ts xs)
    (top : Usize) (ht : Opener ts xs.length top.val) : Indexed ts (xs ++ [top]) := by
  intro i hi
  by_cases hl : i < xs.length
  · rw [List.getElem_append_left hl]
    exact h i hl
  · simp only [List.length_append, List.length_singleton] at hi
    have he : i = xs.length := by scalar_tac
    subst i
    simpa using ht

private theorem rawDepth_succ {ts : List Spec.Tok} {i : Nat} {t : Spec.Tok}
    (ht : ts[i]? = some t) (src : List Nat) (d : Nat) :
    rawDepth ts (i + 1) src d =
      if t.kind = .FstringEnd ∨ t.kind = .TstringEnd then rawDepth ts i src (d + 1)
      else if t.kind = .FstringStart ∨ t.kind = .TstringStart then
        if d = 0 then Spec.prefixHas src (Spec.tokSpan ts i) 114 82
        else rawDepth ts i src (d - 1)
      else rawDepth ts i src d := by
  have hi : i + 1 ≤ ts.length := (List.getElem?_eq_some_iff.mp ht).1
  unfold rawDepth
  rw [Spec.enclosingRawLoop]
  simp [hi, ht, Spec.tokSpan]

private theorem opener_step (ts : List Spec.Tok) (xs : alloc.vec.Vec Usize) (i top : Usize)
    (t : token.Token) (hs : ts[i.val]? = some (specTok t)) (hi : i.val < Usize.max)
    (hx : xs.val.length = i.val + 1) (hv : Indexed ts xs.val) (ht : Opener ts i.val top.val)
    (b : Bool) (hb : b = true ↔ t.kind = .FstringStart ∨ t.kind = .TstringStart) :
    (if b then i + 1#usize else do
      let close ← string.is_string_end t.kind
      if close then
        if top > 0#usize then
          let j ← top - 1#usize
          xs.index_usize j
        else ok top
      else ok top) ⦃ x => Opener ts (i.val + 1) x.val ⦄ := by
  have htop := ht.1
  split
  · rename_i h
    step as ⟨x, hval⟩
    rw [hval]
    refine ⟨le_rfl, fun src d => ?_⟩
    rw [rawDepth_succ hs]
    rcases hb.mp h with hk | hk <;> simp [specTok, hk]
  · rename_i h
    have hstart := mt hb.mpr h
    step with is_string_end_eq t.kind as ⟨end_, hend⟩
    split
    · rename_i hc
      have hclose := hend.mp hc
      split
      · have hn : top.val ≠ 0 := by scalar_tac
        step as ⟨j, hj⟩
        step as ⟨x, hval⟩
        have hprev : Opener ts (top.val - 1) x.val := by
          rw [hval, ← hj]
          exact hv j.val _
        refine ⟨Nat.le_trans hprev.1 (by scalar_tac), fun src d => ?_⟩
        rw [rawDepth_succ hs]
        simp only [specTok, hclose, ↓reduceIte, ht.2 src (d + 1), hn, Nat.succ_ne_zero,
          Nat.add_sub_cancel]
        exact hprev.2 src d
      · have hz : top.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨by scalar_tac, fun src d => ?_⟩
        rw [rawDepth_succ hs]
        simp only [specTok, hclose, ↓reduceIte, ht.2 src (d + 1), hz]
    · rename_i hc
      have hclose := mt hend.mpr hc
      simp only [WP.spec_ok]
      refine ⟨by scalar_tac, fun src d => ?_⟩
      rw [rawDepth_succ hs]
      simp only [specTok, hclose, hstart, ↓reduceIte]
      exact ht.2 src d

private theorem string_openers_loop_eq (tokens : Slice token.Token) (xs : alloc.vec.Vec Usize)
    (i top : Usize) (hlen : xs.val.length = i.val)
    (hx : Indexed (tokens.val.map specTok) xs.val)
    (ht : Opener (tokens.val.map specTok) i.val top.val) :
    string.string_openers_loop tokens xs i top ⦃ v => Indexed (tokens.val.map specTok) v.val ⦄ := by
  unfold string.string_openers_loop
  dsimp only
  split
  · have hi : i.val < tokens.val.length := by scalar_tac
    step as ⟨ys, hy⟩
    step as ⟨t, htok⟩
    have hs : (tokens.val.map specTok)[i.val]? = some (specTok t) := by simp [hi, htok]
    have hv : Indexed (tokens.val.map specTok) ys.val := by
      rw [hy]
      exact hx.push top (by rw [hlen]; exact ht)
    have hys : ys.val.length = i.val + 1 := by simp [hy, hlen]
    step with is_string_start_eq t.kind as ⟨b, hb⟩
    step with opener_step _ ys i top t hs (by scalar_tac) hys hv ht b hb as ⟨top1, ht1⟩
    step as ⟨i1, hi1⟩
    exact string_openers_loop_eq tokens ys i1 top1 (by rw [hi1, hys]) hv (by rw [hi1]; exact ht1)
  · exact (WP.spec_ok _).mpr hx
termination_by tokens.length - i.val
decreasing_by scalar_decr_tac

private theorem string_openers_valid (tokens : Slice token.Token) :
    string.string_openers tokens ⦃ v => Indexed (tokens.val.map specTok) v.val ⦄ := by
  unfold string.string_openers alloc.vec.Vec.with_capacity
  apply string_openers_loop_eq
  · rfl
  · simp [Indexed, alloc.vec.Vec.new]
  · simp [Opener, rawDepth, Spec.enclosingRawLoop]

@[step]
theorem string_openers_spec (tokens : Slice token.Token) :
    string.string_openers tokens ⦃ v => string.string_openers tokens = ok v ⦄ := by
  obtain ⟨v, hv, _⟩ := result_witness (string_openers_valid tokens)
  rw [hv, WP.spec_ok]

@[step]
theorem prepare_format_spec (toks : alloc.vec.Vec token.Token) (s : Parser)
    (hg : Good toks s) (pos : Usize) :
    string.prepare_format s pos ⦃ s' => Good toks s' ∧ Grow s s' ∧
      viewOf s' = viewOf s ∧ s'.memo = s.memo ⦄ := by
  unfold string.prepare_format
  simp only [alloc.vec.Vec.is_empty, Std.bind_ok]
  split
  · step with has_wide_format_spec s.tokens.deref pos as ⟨wide⟩
    split
    · step with string_openers_spec s.tokens.deref as ⟨xs, hx⟩
      exact ⟨⟨hg.1, hg.2.1, hg.2.2.memo, fun _ => hx⟩, ⟨rfl, View.Sub.refl _, id⟩, rfl⟩
    · exact (WP.spec_ok _).mpr ⟨hg, Grow.refl _, rfl, rfl⟩
  · exact (WP.spec_ok _).mpr ⟨hg, Grow.refl _, rfl, rfl⟩

theorem opener_raw_code (toks : alloc.vec.Vec token.Token) (openers : alloc.vec.Vec Usize)
    (ho : string.string_openers (alloc.vec.Vec.deref toks) = ok openers)
    (i : Nat) (hi : i < openers.val.length) :
    let top := openers.val[i].val
    top ≤ i ∧ ∀ src, Spec.enclosingRaw src (specToks toks) i =
      if top = 0 then false else Spec.prefixHas src (Spec.tokSpan (specToks toks) (top - 1)) 114 82 := by
  have h := string_openers_valid (alloc.vec.Vec.deref toks)
  have hd : (alloc.vec.Vec.deref toks).val = toks.val := by simp [alloc.vec.Vec.deref]
  rw [ho, WP.spec_ok, hd] at h
  have hv := h i hi
  refine ⟨hv.1, fun src => ?_⟩
  simpa only [rawDepth, Spec.enclosingRaw, specToks, ↓reduceIte] using hv.2 src 0

end seedbed_python.parser
