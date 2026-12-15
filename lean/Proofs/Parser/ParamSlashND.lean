import Proofs.Parser.ParamFam
import Proofs.Parser.CompClauses
import Proofs.Parser.LambdaBase
import Proofs.Parser.ListRepeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev LoopFn := Slice U8 → Parser → Usize → Sequence →
  Result (core.result.Result Sequence error.ParseError × Parser)

def ndLoopBody (fP : RuleFn) (self : LoopFn) : LoopFn := fun source state budget sequence => do
  let (r, state1) ← fP source state sequence.«end» budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok sequence, state1)
    | some hit =>
      if hit.«end» > sequence.«end»
      then
        let v ← alloc.vec.Vec.push sequence.items hit.value
        self source state1 budget { items := v, «end» := hit.«end» }
      else ok (core.result.Result.Ok sequence, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Sequence (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem repeat_nd_loop_stepK (rP : Spec.Rule) (fP : RuleFn) (fLoop : LoopFn)
    (loop_eq : ∀ src s y q, fLoop src s y q = ndLoopBody fP fLoop src s y q)
    (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hf : f ≤ y.val / 2)
    (hfitE : ∀ e : Nat, pos0.val ≤ e → SeedsFit rP seeds e)
    (hP : RuleSpec st toks src rP fP y) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → q.«end».val < toks.val.length →
      SeqL toks pos0 q → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      fLoop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPostN st toks src seeds rP f pos0 q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hlt hq hgd hml hm hms
    rw [loop_eq]
    unfold ndLoopBody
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
        exact iterAns_fail (StepN st src toks rP) (ev_run a6)
      | some hit =>
        simp only []
        obtain ⟨v, hsa, hmv⟩ := a6
        have hev : Eventually (fun n => StepN st src toks rP n q.«end».val)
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
            exact iterNone_next _ (mono_run st _ _ q.«end».val rP) hev hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, Or.inl rfl, a5, a7, [], [], by simp, .nil, fun _ => rfl,
            fun h => absurd rfl h, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepN st src toks rP) hev (by scalar_tac)

end seedbed_python.parser
