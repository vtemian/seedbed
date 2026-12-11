import Proofs.Parser.Step
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def entryOf : Option (Hit tree.NodeId) → Memo
  | none => .NoMatch
  | some hit => .Matched hit.value hit.«end»

theorem row_put_exact (row : MemoRow) (rule : Memoized) (e : Memo) :
    row_put row rule e ⦃ row' => ∀ r, memoAt row' r = if r = rule then e else memoAt row r ⦄ := by
  unfold row_put
  cases rule <;> simp only [WP.spec_ok] <;> intro r <;> cases r <;> simp [memoAt]

theorem memo_get_exact (s : Parser) (pos : Usize) (rule : Memoized) :
    memo_get s pos rule ⦃ m => (∀ h : pos.val < s.memo.val.length, m = memoAt s.memo.val[pos.val] rule) ∧
      (s.memo.val.length ≤ pos.val → m = .Unknown) ⦄ := by
  unfold memo_get
  dsimp only
  split
  · step as ⟨mr, hmr⟩
    cases rule <;> simp only [row_get, memoAt, hmr, WP.spec_ok] <;> exact ⟨fun _ => trivial, fun h => by scalar_tac⟩
  · simp only [WP.spec_ok]
    constructor
    · intro h
      scalar_tac
    · simp

theorem memo_put_exact (s : Parser) (pos : Usize) (rule : Memoized) (e : Memo) :
    memo_put s pos rule e ⦃ s' => s'.tokens = s.tokens ∧ s'.nodes = s.nodes ∧
      ∃ hl : s'.memo.val.length = s.memo.val.length, ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then e else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ := by
  unfold memo_put
  dsimp only
  split
  · rename_i hlt
    step as ⟨mr, hmr⟩
    step with row_put_exact mr rule e as ⟨mr1, hmr1⟩
    step as ⟨x, back, hx, hback⟩
    subst hback
    refine ⟨by simp, ?_⟩
    intro i hi r
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · rename_i heq
      subst heq
      rw [hmr1 r, hmr]
      by_cases hr : r = rule <;> simp [hr]
    · rename_i hne
      have : ¬ (i = pos.val ∧ r = rule) := fun h => hne (by rw [h.1])
      simp only [this, ↓reduceIte]
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨by simp, by simp, by simp, fun i hi r => ?_⟩
    have : ¬ (i = pos.val ∧ r = rule) := fun h => by scalar_tac
    simp only [this, ↓reduceIte]

theorem remember_exact (s : Parser) (pos : Usize) (rule : Memoized) (found : Option (Hit tree.NodeId)) :
    remember s pos rule found ⦃ r s' => r = .Ok found ∧ s'.tokens = s.tokens ∧ s'.nodes = s.nodes ∧
      ∃ hl : s'.memo.val.length = s.memo.val.length, ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then entryOf found else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ := by
  unfold remember
  cases found with
  | none =>
    step with memo_put_exact as ⟨s1, h1, h2, h3, h4⟩
    step*
    exact ⟨by simp_all, h1, h2, h3, h4⟩
  | some hit =>
    step with memo_put_exact as ⟨s1, h1, h2, h3, h4⟩
    step*
    exact ⟨by simp_all, h1, h2, h3, h4⟩

theorem memo_update {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (s s' : Parser) (pos : Usize) (rule : Memoized)
    (found : Option (Hit tree.NodeId)) (fuel : Nat)
    (hg : Good toks s) (hm : MemoCorrect st (specSrc src) (specToks toks) seeds s.nodes.val s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hf : HitOk toks pos s (.Ok found)) (hsol : Solid toks (.Ok found))
    (hseed : seeds rule pos.val = none)
    (ha : Agrees st (specSrc src) (specToks toks) (specRule rule) pos.val fuel s.nodes.val (.Ok found))
    (e1 : s'.tokens = s.tokens) (e2 : s'.nodes = s.nodes)
    (hl : s'.memo.val.length = s.memo.val.length)
    (e3 : ∀ i (h : i < s'.memo.val.length) r, memoAt s'.memo.val[i] r =
      if i = pos.val ∧ r = rule then entryOf found else memoAt (s.memo.val[i]'(hl ▸ h)) r) :
    Good toks s' ∧ Grow s s' ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds s'.nodes.val s'.memo.val ∧
      MemoSolid toks s'.memo.val := by
  refine ⟨⟨e1.trans hg.1, fun i hi r => ?_⟩, ⟨hl, by rw [e2]⟩, ⟨hm.1, fun i hi r => ?_⟩,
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
    rw [e2]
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

theorem MemoCorrect.seed {X : Type} [DecidableEq X] {st : Spec.Stubs X} {src : List Nat}
    {toks : List Spec.Tok} {seeds : Seeds} {nodes : List tree.Node} {memo memo' : List MemoRow}
    {m : Memoized} {pos : Nat} {best : Spec.Res Spec.Value} {e : Memo}
    (hm : MemoCorrect st src toks seeds nodes memo) (hlr : (specRule (X := X) m).leftRecursive = true)
    (hs : SeedOk nodes best e) (hl : memo'.length = memo.length)
    (he : ∀ i (h : i < memo'.length) r, memoAt memo'[i] r =
      if i = pos ∧ r = m then e else memoAt (memo[i]'(hl ▸ h)) r) :
    MemoCorrect st src toks (addSeed seeds m pos best) nodes memo' := by
  refine ⟨fun r i b hb => ?_, fun i hi r => ?_⟩
  · simp only [addSeed] at hb
    split at hb
    · rename_i hc
      obtain ⟨rfl, -⟩ := hc
      exact hlr
    · exact hm.1 r i b hb
  · have h2 := hm.2 i (hl ▸ hi) r
    simp only [addSeed]
    rw [he i hi r]
    by_cases hc : r = m ∧ i = pos
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, ↓reduceIte]
      exact hs
    · have hc' : ¬ (i = pos ∧ r = m) := fun h => hc ⟨h.2, h.1⟩
      simp only [hc, hc', ↓reduceIte]
      exact h2

theorem seeds_fit_while_growing {X : Type} (m : Memoized) (pos : Nat) (best : Spec.Res Spec.Value)
    (callee : Spec.Rule X) (hr : rank callee < rank (specRule (X := X) m)) :
    SeedsFit callee (addSeed noSeeds m pos best) pos :=
  SeedsFit.add best (SeedsFit.empty _ _) hr

theorem seeds_fit_excludes_earlier_call {X : Type} (best : Spec.Res Spec.Value) :
    ¬ SeedsFit (X := X) .power (addSeed noSeeds .Term 1 best) 0 := by
  intro h
  rcases h .Term 1 best (by simp [addSeed]) with h1 | ⟨h1, -⟩ <;> simp at h1

end seedbed_python.parser
