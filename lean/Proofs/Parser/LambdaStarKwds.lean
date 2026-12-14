import Proofs.Parser.LambdaSlashDefSpec
import Proofs.Parser.LambdaMaybeThen
import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def OptRel (l : View) (ko : Option tree.NodeId) (T : Spec.PTree Spec.Value) : Prop :=
  (ko = none ∧ T = .opt none) ∨
    ∃ k v, ko = some k ∧ T = .opt (some (.val (.node v))) ∧ Means l k v

theorem OptRel.grow {l l' : View} {ko : Option tree.NodeId} {T : Spec.PTree Spec.Value}
    (h : OptRel l ko T) (hs : l.Sub l') : OptRel l' ko T := by
  rcases h with h | ⟨k, v, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, v, h1, h2, h3.grow hs⟩

theorem OptRel.optNode {l : View} {ko : Option tree.NodeId} {T : Spec.PTree Spec.Value}
    (h : OptRel l ko T) : MeansO l ko (Spec.optNode T) := by
  rcases h with ⟨h1, h2⟩ | ⟨k, v, h1, h2, h3⟩
  · subst h1 h2; trivial
  · subst h1 h2; exact h3

theorem OptRel.bound {l : View} {ko : Option tree.NodeId} {T : Spec.PTree Spec.Value}
    (h : OptRel l ko T) : ∀ k, ko = some k → k.val < l.nodes.length := by
  rcases h with ⟨h1, h2⟩ | ⟨k, v, h1, h2, h3⟩
  · intro k hk; rw [h1] at hk; exact absurd hk (by simp)
  · intro k' hk; rw [h1] at hk; obtain rfl := Option.some.inj hk; exact Means.lt h3

def OptKwdsPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (p : Usize) (f : Nat) (s' : Parser) :
    core.result.Result (Option tree.NodeId × Usize) error.ParseError → Prop
  | .Ok (ko, e) => p.val ≤ e.val ∧ e.val ≤ toks.val.length ∧ (e.val = p.val ∨ SolidEnd toks e.val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧ (∀ k, ko = some k → k.val < s'.arena.nodes.val.length) ∧
      ∃ T, OptRel (viewOf s') ko T ∧ ∀ acc, Eventually (fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref .lambda_kwds)] acc p.val)
          (.ok (.seq (acc ++ [T])) e.val)
  | .Err (.InvalidSyntax _) => ∀ acc, Eventually (fun n =>
      SQ st (specSrc src) (specToks toks) n [.opt (.ref .lambda_kwds)] acc p.val) .error
  | .Err (.TooDeep _) => ∀ acc, SQ st (specSrc src) (specToks toks) f [.opt (.ref .lambda_kwds)] acc p.val = none
  | .Err .TooLarge => (viewOf s').Big

theorem optional_kwds_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (p : Usize)
    (hp : p.val < toks.val.length) (hfit : SeedsFit .lambda_kwds seeds p.val)
    (hK : RuleSpec st toks src .lambda_kwds lambda.parse_lambda_kwds y) (s : Parser)
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    lambda.optional_kwds src s p y ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      OptKwdsPost st toks src seeds p f s' r ⦄ := by
  unfold lambda.optional_kwds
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
      simp only [OptKwdsPost]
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
      simp only [OptKwdsPost]
      refine ⟨h31, h32, Or.inr g4, g5, g7, fun k hk => ?_, .opt (some (.val (.node v))),
        Or.inr ⟨hit.value, v, rfl, rfl, hmv⟩, fun acc => ?_⟩
      · have : hit.value = k := by simpa using hk
        subst this
        exact h33
      · simp only [sq_opt_ref]
        exact eventually_bind (ev_run hsa) (eventually_const (fun n => by simp [optKR, resOf, SQ_nil]))

end seedbed_python.parser
