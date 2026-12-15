import Proofs.Parser.LambdaStarKwds
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def optKwdsBody (fK : RuleFn) : Slice U8 → Parser → Usize → Usize →
    Result (core.result.Result (Option tree.NodeId × Usize) error.ParseError × Parser) :=
  fun source state pos budget => do
  let (r, state1) ← fK source state pos budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok (none, pos), state1)
    | some hit => ok (core.result.Result.Ok (some hit.value, hit.«end»), state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option tree.NodeId × Usize) (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

def OptKwdsPostK (rK : Spec.Rule) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (p : Usize) (f : Nat) (s' : Parser) :
    core.result.Result (Option tree.NodeId × Usize) error.ParseError → Prop
  | .Ok (ko, e) => p.val ≤ e.val ∧ e.val ≤ toks.val.length ∧ (e.val = p.val ∨ SolidEnd toks e.val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧ (∀ k, ko = some k → k.val < s'.arena.nodes.val.length) ∧
      ∃ T, OptRel (viewOf s') ko T ∧ ∀ acc, Eventually (fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref rK)] acc p.val)
          (.ok (.seq (acc ++ [T])) e.val)
  | .Err (.InvalidSyntax _) => ∀ acc, Eventually (fun n =>
      SQ st (specSrc src) (specToks toks) n [.opt (.ref rK)] acc p.val) .error
  | .Err (.TooDeep _) => ∀ acc, SQ st (specSrc src) (specToks toks) f [.opt (.ref rK)] acc p.val = none
  | .Err .TooLarge => (viewOf s').Big

theorem optional_kwds_specK (rK : Spec.Rule) (fK : RuleFn)
    (fOpt : Slice U8 → Parser → Usize → Usize →
      Result (core.result.Result (Option tree.NodeId × Usize) error.ParseError × Parser))
    (opt_eq : ∀ src s p y, fOpt src s p y = optKwdsBody fK src s p y) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (p : Usize)
    (hp : p.val < toks.val.length) (hfit : SeedsFit rK seeds p.val)
    (hK : RuleSpec st toks src rK fK y) (s : Parser)
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    fOpt src s p y ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      OptKwdsPostK rK st toks src seeds p f s' r ⦄ := by
  rw [opt_eq]
  unfold optKwdsBody
  step with hK seeds s p he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      refine ⟨g1, g2, ?_⟩
      cases e with
      | InvalidSyntax o =>
        intro acc
        simp only [sq_opt_ref]
        exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [optKR, resOf]))
      | TooDeep o =>
        intro acc
        simp only [sq_opt_ref]
        rw [run_none_of_parseRule (parseRule_none_le st _ _ hf g6)]
        rfl
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      refine ⟨g1, g2, ?_⟩
      simp only [OptKwdsPostK]
      refine ⟨Nat.le_refl _, by scalar_tac, Or.inl trivial, g5, g7, fun k hk => by simp at hk,
        .opt none, Or.inl ⟨rfl, rfl⟩, fun acc => ?_⟩
      simp only [sq_opt_ref]
      exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [optKR, resOf, SQ_nil]))
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      step*
      refine ⟨g1, g2, ?_⟩
      simp only [OptKwdsPostK]
      refine ⟨h31, h32, Or.inr g4, g5, g7, fun k hk => ?_, .opt (some (.val (.node v))),
        Or.inr ⟨hit.value, v, rfl, rfl, hmv⟩, fun acc => ?_⟩
      · have : hit.value = k := by simpa using hk
        subst this
        exact h33
      · simp only [sq_opt_ref]
        exact eventually_bind (ev_run hsa) (eventually_const (fun n => by simp [optKR, resOf, SQ_nil]))

end seedbed_python.parser
