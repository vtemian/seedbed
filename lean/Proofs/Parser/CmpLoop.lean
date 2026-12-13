import Proofs.Parser.CmpPairs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem solidEnd_lt {toks : alloc.vec.Vec token.Token} (he : EndsEof toks) {e : Nat}
    (h : SolidEnd toks e) : e < toks.val.length := by
  obtain ⟨h0, hk⟩ := he
  obtain ⟨hpos, hlt, hl⟩ := h
  by_contra hc
  have : e - 1 = toks.val.length - 1 := by scalar_tac
  simp only [this, hk, Spec.isLayoutKind] at hl
  exact absurd hl (by simp)

def RepPostP (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (q : expression.Comparisons) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result expression.Comparisons error.ParseError → Prop
  | .Ok q' => PairsOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ SolidEnd toks q'.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ops ids acc', q'.ops.val = q.ops.val ++ ops ∧ q'.comparators.val = q.comparators.val ++ ids ∧
        (ids ≠ [] → q.«end».val < q'.«end».val) ∧ CollectsP (viewOf s') ops ids acc' ∧
        IterAns (StepP st src toks) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepP st src toks) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepP st src toks) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_pairs_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val ≤ e → SeedsFit .compare_op_bitwise_or_pair seeds e)
    (hP : PairSpec st toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair y) :
    ∀ (n : Nat) (s : Parser) (q : expression.Comparisons) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → PairsOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      expression.repeat_compare_pair_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostP st toks src seeds f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hq hse hgd hml hm hms
    unfold expression.repeat_compare_pair_loop
    step with hP seeds s q.«end» he (hfitE q.«end».val hpe) hgd (solidEnd_lt he hse) hml hm hms as
      ⟨r1, s1, h1⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y' => exact nomatch y'
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        subst_vars
        refine ⟨a1, a2, ?_⟩
        cases e with
        | InvalidSyntax o => exact iterAns_error _ (ev_run a6)
        | TooDeep o => exact iterNone_here _ (run_none_of_parseRule (parseRule_none_le st _ _ hf a6))
        | TooLarge => exact a6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        refine ⟨a1, a2, hq, Nat.le_refl _, hse, a5, a7, [], [], [], by simp, by simp, fun h => absurd rfl h,
          .nil, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepP st src toks) (ev_run a6)
      | some hit =>
        obtain ⟨⟨co, ni⟩, e⟩ := hit
        simp only []
        obtain ⟨v, hsa, hmv⟩ := a6
        have hev : Eventually (fun n => StepP st src toks n q.«end».val) (.ok (.val (.cmp co v)) e.val) :=
          ev_run hsa
        obtain ⟨h1, h2, h3⟩ := a3
        obtain ⟨hq1, hq2, hq3⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < e.val := by scalar_tac
          step as ⟨ops1, hops1⟩
          step as ⟨cs1, hcs1⟩
          step with ih s1 ⟨ops1, cs1, e⟩ (acc ++ [.val (.cmp co v)])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac)
            (by unfold PairsOk; simp only [hops1, hcs1, List.length_append, List.length_singleton]
                exact ⟨h2, by scalar_tac, by scalar_tac⟩)
            (by unfold SolidEnd; exact a4) a1 (by rw [a2.1]; exact hml) a5 a7 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : Means (viewOf s3) ni v := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ops2, ids, acc', c6, c6b, c9, c7, c8⟩ =>
            refine ⟨c1, by simp only [] at c2; scalar_tac, c3, c4, c5, co :: ops2, ni :: ids,
              .val (.cmp co v) :: acc', ?_, ?_, fun _ => by simp only [] at c2; scalar_tac, .cons hmv3 c7, ?_⟩
            · simp only [] at c6
              rw [c6, hops1]
              simp
            · simp only [] at c6b
              rw [c6b, hcs1]
              simp
            · have e' : acc ++ [Spec.PTree.val (.cmp co v)] ++ acc' =
                  acc ++ Spec.PTree.val (.cmp co v) :: acc' := by simp
              rw [e'] at c8
              exact iterAns_next _ hev hgt' h2 c8
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev hgt' h2 c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (mono_run st _ _ q.«end».val .compare_op_bitwise_or_pair) hev hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2, hq3⟩, Nat.le_refl _, hse, a5, a7, [], [], [], by simp, by simp,
            fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepP st src toks) hev (by scalar_tac)

theorem repeat_pairs_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val ≤ e → SeedsFit .compare_op_bitwise_or_pair seeds e)
    (hP : PairSpec st toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair y)
    (s : Parser) (q : expression.Comparisons) (acc : List (Spec.PTree Spec.Value))
    (hpe : pos0.val ≤ q.«end».val) (hq : PairsOk toks q) (hse : SolidEnd toks q.«end».val)
    (hgd : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    expression.repeat_compare_pair src s y q ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ RepPostP st toks src seeds f q acc s' r ⦄ := by
  unfold expression.repeat_compare_pair
  exact repeat_pairs_loop_step st toks src seeds hr he y f pos0 hf hfitE hP (toks.val.length - q.«end».val + 1)
    s q acc (by scalar_tac) hpe hq hse hgd hml hm hms

end seedbed_python.parser
