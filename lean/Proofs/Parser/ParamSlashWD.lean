import Proofs.Parser.ParamSlashNDRule
import Proofs.Parser.LambdaPairLoopBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

structure PairSeqKit where
  PS : Type
  build : alloc.vec.Vec NameDefaultPair → Usize → PS
  items : PS → alloc.vec.Vec NameDefaultPair
  fin : PS → Usize
  fin_build : ∀ a b, fin (build a b) = b
  items_build : ∀ a b, items (build a b) = a

attribute [simp] PairSeqKit.fin_build PairSeqKit.items_build

def NdSeqLK (PK : PairSeqKit) (toks : alloc.vec.Vec token.Token) (pos0 : Usize) (q : PK.PS) : Prop :=
  (PK.items q).val.length + pos0.val ≤ (PK.fin q).val ∧ (PK.fin q).val ≤ toks.val.length

def NdRepPostK (PK : PairSeqKit) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (N : Spec.Rule) (f : Nat) (pos0 : Usize) (q : PK.PS)
    (acc : List (Spec.PTree Spec.Value)) (s' : Parser) : core.result.Result PK.PS error.ParseError → Prop
  | .Ok q' => NdSeqLK PK toks pos0 q' ∧ (PK.fin q).val ≤ (PK.fin q').val ∧
      ((PK.fin q').val = (PK.fin q).val ∨ SolidEnd toks (PK.fin q').val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ ids acc', (PK.items q').val = (PK.items q).val ++ ids ∧ CollectsND (viewOf s') ids acc' ∧
        (acc' = [] → (PK.fin q').val = (PK.fin q).val) ∧ (acc' ≠ [] → (PK.fin q).val < (PK.fin q').val) ∧
        IterAns (StepN st src toks N) toks.val.length acc (PK.fin q).val (.ok (.list (acc ++ acc')) (PK.fin q').val)
  | .Err (.InvalidSyntax _) => IterAns (StepN st src toks N) toks.val.length acc (PK.fin q).val .error
  | .Err (.TooDeep _) => IterNone (StepN st src toks N) f acc (PK.fin q).val
  | .Err .TooLarge => (viewOf s').Big

def wdLoopBody (PK : PairSeqKit) (fW : PairFnT NameDefaultPair)
    (self : Slice U8 → Parser → Usize → PK.PS → Result (core.result.Result PK.PS error.ParseError × Parser)) :
    Slice U8 → Parser → Usize → PK.PS → Result (core.result.Result PK.PS error.ParseError × Parser) :=
  fun source state budget sequence => do
  let (r, state1) ← fW source state (PK.fin sequence) budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok sequence, state1)
    | some hit =>
      if hit.«end» > PK.fin sequence
      then
        let v ← alloc.vec.Vec.push (PK.items sequence) hit.value
        self source state1 budget (PK.build v hit.«end»)
      else ok (core.result.Result.Ok sequence, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        PK.PS (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)


theorem repeat_wd_loop_stepK (PK : PairSeqKit) (rW : Spec.Rule) (fW : PairFnT NameDefaultPair)
    (fLoop : Slice U8 → Parser → Usize → PK.PS → Result (core.result.Result PK.PS error.ParseError × Parser))
    (loop_eq : ∀ src s y q, fLoop src s y q = wdLoopBody PK fW fLoop src s y q)
    (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val ≤ e → SeedsFit rW seeds e)
    (hP : SpecG st toks src rW fW y) :
    ∀ (n : Nat) (s : Parser) (q : PK.PS) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - (PK.fin q).val < n → pos0.val ≤ (PK.fin q).val → (PK.fin q).val < toks.val.length →
      NdSeqLK PK toks pos0 q → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      fLoop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ NdRepPostK PK st toks src seeds rW f pos0 q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hlt hq hgd hml hm hms
    rw [loop_eq]
    unfold wdLoopBody
    step with hP seeds s (PK.fin q) he (hfitE (PK.fin q).val hpe) hgd hlt hml hm hms as ⟨r1, s1, h1⟩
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
        exact iterAns_fail (StepN st src toks rW) (ev_run a6)
      | some hit =>
        simp only []
        obtain ⟨v, hsa, hmv⟩ := a6
        obtain ⟨va, vo, rfl, hm1, hm2⟩ := hmv
        have hev : Eventually (fun n => StepN st src toks rW n (PK.fin q).val)
            (.ok (.val (.param va vo)) hit.«end».val) := ev_run hsa
        obtain ⟨h1', h2', h3'⟩ := a3
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : (PK.fin q).val < hit.«end».val := by scalar_tac
          have hneof : hit.«end».val < toks.val.length := solidEnd_lt he a4
          step as ⟨v1, hv1⟩
          step with ih s1 (PK.build v1 hit.«end») (acc ++ [.val (.param va vo)])
            (by simp only [PairSeqKit.fin_build]; scalar_tac) (by simp only [PairSeqKit.fin_build]; scalar_tac)
            (by simp only [PairSeqKit.fin_build]; exact hneof)
            (by
              refine ⟨?_, by simp only [PairSeqKit.fin_build]; exact h2'⟩
              simp only [PairSeqKit.items_build, PairSeqKit.fin_build, hv1, List.length_append,
                List.length_singleton]
              scalar_tac)
            a1 (by rw [a2.1]; exact hml) a5 a7 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids2, acc2, c6, c7, c8, c9, c10⟩ =>
            simp only [PairSeqKit.fin_build, PairSeqKit.items_build] at c1 c2 c3 c6 c8 c9 c10
            refine ⟨c1, by scalar_tac, Or.inr ?_, c4, c5, hit.value :: ids2, .val (.param va vo) :: acc2, ?_,
              .cons (hm1.grow f2.2) (hm2.grow f2.2) c7, fun h => by simp at h, fun _ => by scalar_tac, ?_⟩
            · rcases c3 with h | h
              · rw [h]; exact a4
              · exact h
            · rw [c6, hv1]
              simp
            · have e' : acc ++ [Spec.PTree.val (.param va vo)] ++ acc2 =
                  acc ++ Spec.PTree.val (.param va vo) :: acc2 := by simp
              rw [e'] at c10
              exact iterAns_next _ hev hgt' h2' c10
          | .Err (.InvalidSyntax _), c =>
            exact iterAns_next _ hev hgt' h2' (by simpa only [NdRepPostK, PairSeqKit.fin_build] using c)
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (mono_run st _ _ (PK.fin q).val rW) hev hgt'
              (by simpa only [NdRepPostK, PairSeqKit.fin_build] using c)
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
            fun h => absurd rfl h, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepN st src toks rW) hev (by scalar_tac)

end seedbed_python.parser
