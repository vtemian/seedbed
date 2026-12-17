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

theorem memo_get_exact (s : Parser) (pos : Usize) (rule : Memoized) :
    memo_get s pos rule ⦃ m => (∀ h : pos.val < s.memo.val.length, m = memoAt s.memo.val[pos.val] rule) ∧
      (s.memo.val.length ≤ pos.val → m = .Unknown) ⦄ := by
  unfold memo_get
  dsimp only
  split
  · step as ⟨mr, hmr⟩
    step with row_get_exact as ⟨e, he⟩
    exact ⟨fun _ => by rw [he, hmr], fun h => by scalar_tac⟩
  · simp only [WP.spec_ok]
    constructor
    · intro h
      scalar_tac
    · simp

theorem memo_put_exact (s : Parser) (pos : Usize) (rule : Memoized) (e : Memo)
    (hs : Storable e) :
    memo_put s pos rule e ⦃ s' => s'.tokens = s.tokens ∧ s'.arena = s.arena ∧
      ∃ hl : s'.memo.val.length = s.memo.val.length, ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then e else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ := by
  unfold memo_put
  dsimp only
  split
  · rename_i hlt
    step as ⟨mr, back, hmr, hback⟩
    step with row_put_stored mr rule e as ⟨mr1, hmr1⟩
    subst hback
    refine ⟨by simp, ?_⟩
    intro i hi r
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · rename_i heq
      subst heq
      rw [hmr1 r, stored_eq hs, hmr]
      by_cases hr : r = rule <;> simp [hr]
    · rename_i hne
      have : ¬ (i = pos.val ∧ r = rule) := fun h => hne (by rw [h.1])
      simp only [this, ↓reduceIte]
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨by simp, by simp, by simp, fun i hi r => ?_⟩
    have : ¬ (i = pos.val ∧ r = rule) := fun h => by scalar_tac
    simp only [this, ↓reduceIte]

theorem remember_exact (s : Parser) (pos : Usize) (rule : Memoized) (found : Option (Hit tree.NodeId))
    (hs : Storable (entryOf found)) :
    remember s pos rule found ⦃ r s' => r = .Ok found ∧ s'.tokens = s.tokens ∧ s'.arena = s.arena ∧
      ∃ hl : s'.memo.val.length = s.memo.val.length, ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then entryOf found else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ := by
  unfold remember
  cases found with
  | none =>
    step with memo_put_exact s pos rule .NoMatch hs as ⟨s1, h1, h2, h3, h4⟩
    step*
    exact ⟨by simp_all, h1, h2, h3, h4⟩
  | some hit =>
    step with memo_put_exact s pos rule (.Matched hit.value hit.«end») hs as ⟨s1, h1, h2, h3, h4⟩
    step*
    exact ⟨by simp_all, h1, h2, h3, h4⟩

theorem memo_update (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (s s' : Parser) (pos : Usize) (rule : Memoized)
    (found : Option (Hit tree.NodeId)) (fuel : Nat)
    (hg : Good toks s) (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hf : HitOk toks pos s (.Ok found)) (hsol : Solid toks (.Ok found))
    (hseed : seeds rule pos.val = none)
    (ha : Agrees (specSrc src) (specToks toks) (specRule rule) pos.val fuel (viewOf s) (.Ok found))
    (e1 : s'.tokens = s.tokens) (e2 : s'.arena = s.arena)
    (hl : s'.memo.val.length = s.memo.val.length)
    (e3 : ∀ i (h : i < s'.memo.val.length) r, memoAt s'.memo.val[i] r =
      if i = pos.val ∧ r = rule then entryOf found else memoAt (s.memo.val[i]'(hl ▸ h)) r) :
    Good toks s' ∧ Grow s s' ∧
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val := by
  refine ⟨⟨e1.trans hg.1, fun i hi r => ?_⟩, ⟨hl, by rw [show viewOf s' = viewOf s by simp only [viewOf, e2]]; exact View.Sub.refl _⟩, ⟨hm.1, fun i hi r => ?_⟩,
    fun i hi r node e he => ?_⟩
  · rw [e3 i hi r, e2]
    split
    · rename_i hc
      obtain ⟨rfl, -⟩ := hc
      cases found with
      | none => trivial
      | some hit => exact ⟨hf.2.2, hf.1, hf.2.1⟩
    · exact hg.2 i _ r
  · have e := e3 i hi r
    rw [show viewOf s' = viewOf s by simp only [viewOf, e2]]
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
