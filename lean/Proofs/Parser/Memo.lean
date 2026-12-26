import Proofs.Parser.Step
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def entryOf : Option (Hit tree.NodeId) → Memo
  | none => .NoMatch
  | some hit => .Matched hit.value hit.«end»

theorem storable_of_fits {toks : alloc.vec.Vec token.Token} {n i : Nat} {e : Memo}
    (h : 3 * (specToks toks).length ≤ U32.max) (hf : MemoFits toks.val.length n i e) :
    Storable e := by
  cases e with
  | Unknown | NoMatch => trivial
  | Matched node e =>
    simp only [specToks, List.length_map] at h
    have := hf.2.2
    unfold Storable
    scalar_tac

theorem storable_of_hit {toks : alloc.vec.Vec token.Token} {s : Parser} {pos : Usize}
    {found : Option (Hit tree.NodeId)} (h : 3 * (specToks toks).length ≤ U32.max)
    (hf : HitOk toks pos s (.Ok found)) : Storable (entryOf found) := by
  cases found with
  | none => trivial
  | some hit =>
    exact storable_of_fits (toks := toks) (n := s.arena.nodes.val.length) (i := pos.val)
      h ⟨hf.2.2, hf.1, hf.2.1⟩

theorem memo_put_exact (s : Parser) (pos : Usize) (rule : Memoized) (e : Memo)
    (hv : StorageValid s) (hs : Storable e) :
    memo_put s pos rule e ⦃ s' => s'.tokens = s.tokens ∧ s'.arena = s.arena ∧
      s'.patterns = s.patterns ∧ StorageValid s' ∧ ∃ hl : s'.memo.val.length = s.memo.val.length,
      ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then e else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ := by
  simpa only [stored_eq hs] using memo_put_stored s pos rule e hv

theorem remember_exact (s : Parser) (pos : Usize) (rule : Memoized) (found : Option (Hit tree.NodeId))
    (hv : StorageValid s) (hs : Storable (entryOf found)) :
    remember s pos rule found ⦃ r s' => r = .Ok found ∧ s'.tokens = s.tokens ∧ s'.arena = s.arena ∧
      s'.patterns = s.patterns ∧ StorageValid s' ∧ ∃ hl : s'.memo.val.length = s.memo.val.length,
      ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then entryOf found else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ := by
  unfold remember
  cases found with
  | none =>
    step with memo_put_exact s pos rule .NoMatch hv hs as ⟨s1, h1, h2, hpats, hv1, h3, h4⟩
    step*
    exact ⟨by simp_all, h1, h2, hpats, hv1, h3, h4⟩
  | some hit =>
    step with memo_put_exact s pos rule (.Matched hit.value hit.«end») hv hs as ⟨s1, h1, h2, hpats, hv1, h3, h4⟩
    step*
    exact ⟨by simp_all, h1, h2, hpats, hv1, h3, h4⟩

theorem memo_update (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (s s' : Parser) (pos : Usize) (rule : Memoized)
    (found : Option (Hit tree.NodeId)) (fuel : Nat)
    (hg : Good toks s) (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hf : HitOk toks pos s (.Ok found)) (hsol : Solid toks (.Ok found))
    (hseed : seeds rule pos.val = none)
    (ha : Agrees (specSrc src) (specToks toks) (specRule rule) pos.val fuel (viewOf s) (.Ok found))
    (e1 : s'.tokens = s.tokens) (e2 : s'.arena = s.arena) (ep : s'.patterns = s.patterns)
    (hv : StorageValid s') (hl : s'.memo.val.length = s.memo.val.length)
    (e3 : ∀ i (h : i < s'.memo.val.length) r, memoAt s'.memo.val[i] r =
      if i = pos.val ∧ r = rule then entryOf found else memoAt (s.memo.val[i]'(hl ▸ h)) r) :
    Good toks s' ∧ Grow s s' ∧
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val := by
  have ev : viewOf s' = viewOf s := by simp only [viewOf, e2]
  refine ⟨⟨e1.trans hg.1, fun i hi r => ?_, hv⟩,
    ⟨hl, by rw [ev]; exact View.Sub.refl _, PatternSafe.transfer e2 ep⟩,
    ⟨hm.1, fun i hi r => ?_⟩, fun i hi r node e he => ?_⟩
  · rw [e3 i hi r, e2]
    split
    · rename_i hc
      obtain ⟨rfl, -⟩ := hc
      cases found with
      | none => trivial
      | some hit => exact ⟨hf.2.2, hf.1, hf.2.1⟩
    · exact hg.2.1 i _ r
  · have e := e3 i hi r
    rw [ev]
    by_cases hc : i = pos.val ∧ r = rule
    · obtain ⟨h1, h2⟩ := hc
      subst h1 h2
      rw [hseed]
      simp only []
      rw [e]
      simp only [and_self, ↓reduceIte]
      cases found with
      | none => exact ha
      | some hit => exact ha
    · have h2 := hm.2 i (hl ▸ hi) r
      rw [e]
      simp only [hc, ↓reduceIte]
      exact h2
  · rw [e3 i hi r] at he
    split at he
    · cases found with
      | none => cases he
      | some hit =>
        simp only [entryOf, Memo.Matched.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hsol
    · exact hms i _ r node e he

theorem seeds_fit_while_growing (m : Memoized) (pos : Nat) (best : Spec.Res Spec.Value)
    (callee : Spec.Rule) (hr : rank callee < rank (specRule m)) :
    SeedsFit callee (addSeed noSeeds m pos best) pos :=
  SeedsFit.add best (SeedsFit.empty _ _) hr

theorem seeds_fit_excludes_earlier_call (best : Spec.Res Spec.Value) :
    ¬ SeedsFit .power (addSeed noSeeds .Primary 1 best) 0 := by
  intro h
  rcases h .Primary 1 best (by simp [addSeed]) with h1 | ⟨h1, -⟩ <;> simp at h1

end seedbed_python.parser
