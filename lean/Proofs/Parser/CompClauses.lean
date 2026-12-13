import Proofs.Parser.CompDict
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

inductive CollectsN (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsN vw [] []
  | cons {id : tree.NodeId} {v : Spec.Node} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → CollectsN vw ids acc → CollectsN vw (id :: ids) (.val (.node v) :: acc)

theorem CollectsN.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsN vw ids acc) (hs : vw.Sub vw') : CollectsN vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem CollectsN.meansAll {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsN vw ids acc) : MeansAll vw ids (Spec.nodesOf acc) := by
  induction h with
  | nil => exact MeansAll.nil _
  | cons hm _ ih =>
    simp only [Spec.nodesOf]
    exact (MeansAll.single hm).append ih

theorem notEof_of_solid {toks : alloc.vec.Vec token.Token} {e : Nat} (h : SolidEnd toks e) : NotEof toks e := by
  obtain ⟨h0, hlt, hl⟩ := h
  refine ⟨h0, hlt, ?_⟩
  intro hk
  rw [hk] at hl
  simp [Spec.isLayoutKind] at hl

def RepPostN (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (f : Nat) (pos0 : Usize) (q : Sequence) (acc : List (Spec.PTree Spec.Value))
    (s' : Parser) : core.result.Result Sequence error.ParseError → Prop
  | .Ok q' => SeqL toks pos0 q' ∧ q.«end».val ≤ q'.«end».val ∧
      (q'.«end».val = q.«end».val ∨ SolidEnd toks q'.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', q'.items.val = q.items.val ++ ids ∧ CollectsN (viewOf s') ids acc' ∧
        (acc' = [] → q'.«end».val = q.«end».val) ∧ (acc' ≠ [] → q.«end».val < q'.«end».val) ∧
        IterAns (StepN st src toks N) toks.val.length acc q.«end».val (.ok (.list (acc ++ acc')) q'.«end».val)
  | .Err (.InvalidSyntax _) => IterAns (StepN st src toks N) toks.val.length acc q.«end».val .error
  | .Err (.TooDeep _) => IterNone (StepN st src toks N) f acc q.«end».val
  | .Err .TooLarge => (viewOf s').Big

theorem repeat_clause_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val ≤ e → SeedsFit .for_if_clause seeds e)
    (hP : RuleSpec st toks src .for_if_clause comprehension.parse_for_if_clause y) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → q.«end».val < toks.val.length →
      SeqL toks pos0 q → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      comprehension.repeat_for_if_clause_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostN st toks src seeds .for_if_clause f pos0 q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hlt hq hgd hml hm hms
    unfold comprehension.repeat_for_if_clause_loop
    step with hP seeds s q.«end» he (hfitE q.«end».val hpe) hgd hlt hml hm hms as ⟨r1, s1, h1⟩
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
        refine ⟨a1, a2, hq, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
          fun h => absurd rfl h, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepN st src toks .for_if_clause) (ev_run a6)
      | some hit =>
        simp only []
        obtain ⟨v, hsa, hmv⟩ := a6
        have hev : Eventually (fun n => StepN st src toks .for_if_clause n q.«end».val)
            (.ok (.val (.node v)) hit.«end».val) := ev_run hsa
        obtain ⟨h1', h2', h3'⟩ := a3
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          have hneof : hit.«end».val < toks.val.length := solidEnd_lt he a4
          step as ⟨v1, hv1⟩
          step with ih s1 ⟨v1, hit.«end»⟩ (acc ++ [.val (.node v)])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac) hneof
            (by
              refine ⟨?_, h2'⟩
              simp only [hv1, List.length_append, List.length_singleton]
              scalar_tac)
            a1 (by rw [a2.1]; exact hml) a5 a7 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : Means (viewOf s3) hit.value v := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids2, acc2, c6, c7, c8, c9, c10⟩ =>
            simp only [] at c1 c2 c3 c6 c8 c9 c10
            refine ⟨c1, by scalar_tac, Or.inr ?_, c4, c5, hit.value :: ids2, .val (.node v) :: acc2, ?_,
              .cons hmv3 c7, fun h => by simp at h, fun _ => by scalar_tac, ?_⟩
            · rcases c3 with h | h
              · rw [h]; exact a4
              · exact h
            · rw [c6, hv1]
              simp
            · have e' : acc ++ [Spec.PTree.val (.node v)] ++ acc2 =
                  acc ++ Spec.PTree.val (.node v) :: acc2 := by simp
              rw [e'] at c10
              exact iterAns_next _ hev hgt' h2' c10
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev hgt' h2' c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (mono_run st _ _ q.«end».val .for_if_clause) hev hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
            fun h => absurd rfl h, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepN st src toks .for_if_clause) hev (by scalar_tac)

end seedbed_python.parser
