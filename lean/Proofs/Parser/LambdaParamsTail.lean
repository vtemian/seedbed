import Proofs.Parser.LambdaParamsFinish
import Proofs.Parser.LambdaSlashDefRule
import Proofs.Parser.LambdaStarEtcRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def OptStarPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (p : Usize) (f : Nat) (s' : Parser) :
    core.result.Result lambda.StarTail error.ParseError → Prop
  | .Ok t => p.val ≤ t.«end».val ∧ t.«end».val ≤ toks.val.length ∧
      (t.«end».val = p.val ∨ SolidEnd toks t.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧ starOptSz t.star_etc + p.val ≤ t.«end».val ∧
      ∃ d, StarMeans (viewOf s') t.star_etc d ∧ ∀ acc, Eventually (fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref .lambda_star_etc)] acc p.val)
          (.ok (.seq (acc ++ [d])) t.«end».val)
  | .Err (.InvalidSyntax _) => ∀ acc, Eventually (fun n =>
      SQ st (specSrc src) (specToks toks) n [.opt (.ref .lambda_star_etc)] acc p.val) .error
  | .Err (.TooDeep _) => ∀ acc,
      SQ st (specSrc src) (specToks toks) f [.opt (.ref .lambda_star_etc)] acc p.val = none
  | .Err .TooLarge => (viewOf s').Big

theorem optional_star_etc_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (p : Usize)
    (hp : p.val < toks.val.length) (hfit : SeedsFit .lambda_star_etc seeds p.val)
    (hS : SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc y) (s : Parser)
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    lambda.optional_star_etc src s p y ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      OptStarPost st toks src seeds p f s' r ⦄ := by
  unfold lambda.optional_star_etc
  step with hS seeds s p he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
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
      | InvalidSyntax o => exact fun acc => opt_ref_error st _ _ .lambda_star_etc [] acc p.val (ev_run g6)
      | TooDeep o =>
        exact fun acc => opt_ref_none st _ _ .lambda_star_etc [] acc p.val f
          (run_none_of_parseRule (parseRule_none_le st _ _ hf g6))
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      refine ⟨g1, g2, ?_⟩
      simp only [OptStarPost]
      refine ⟨Nat.le_refl _, by scalar_tac, Or.inl trivial, g5, g7, by simp [starOptSz], .opt none, rfl,
        fun acc => ?_⟩
      exact opt_ref_fail st _ _ .lambda_star_etc [] acc p.val (ev_run g6)
        (eventually_const (fun n => by simp [SQ_nil]))
    | some hit =>
      simp only []
      obtain ⟨v, hsa, vo, kwo, ko, rfl, h1', h2', h3'⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      step*
      refine ⟨g1, g2, ?_⟩
      simp only [OptStarPost]
      refine ⟨h31, h32, Or.inr g4, g5, g7, by simpa [starOptSz] using h33.2,
        .opt (some (.val (.starEtc vo kwo ko))), ⟨vo, kwo, ko, rfl, h1', h2', h3'⟩, fun acc => ?_⟩
      exact opt_ref_ok st _ _ .lambda_star_etc [] acc p.val hit.«end».val _ (ev_run hsa)
        (eventually_const (fun n => by simp [SQ_nil]))

def TailPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (p : Usize) (f : Nat) (s' : Parser) :
    core.result.Result lambda.ParametersTail error.ParseError → Prop
  | .Ok t => p.val ≤ t.«end».val ∧ t.«end».val ≤ toks.val.length ∧
      (t.«end».val = p.val ∨ SolidEnd toks t.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      t.names_with_default.val.length + starOptSz t.star_etc + p.val ≤ t.«end».val ∧
      ∃ accB d, MeansPairs (viewOf s') t.names_with_default.val (Spec.pairsOf accB) ∧
        StarMeans (viewOf s') t.star_etc d ∧ ∀ acc, Eventually (fun n =>
          SQ st (specSrc src) (specToks toks) n
            [.star (.ref .lambda_param_with_default), .opt (.ref .lambda_star_etc)] acc p.val)
          (.ok (.seq (acc ++ [.list accB] ++ [d])) t.«end».val)
  | .Err (.InvalidSyntax _) => ∀ acc, Eventually (fun n =>
      SQ st (specSrc src) (specToks toks) n
        [.star (.ref .lambda_param_with_default), .opt (.ref .lambda_star_etc)] acc p.val) .error
  | .Err (.TooDeep _) => ∀ acc,
      SQ st (specSrc src) (specToks toks) f
        [.star (.ref .lambda_param_with_default), .opt (.ref .lambda_star_etc)] acc p.val = none
  | .Err .TooLarge => (viewOf s').Big

theorem parameters_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (p : Usize) (hp : p.val < toks.val.length)
    (hfitW : ∀ e : Nat, p.val ≤ e → SeedsFit .lambda_param_with_default seeds e)
    (hfitS : ∀ e : Nat, p.val ≤ e → SeedsFit .lambda_star_etc seeds e)
    (hW : SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default y)
    (hS : SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc y) (s : Parser)
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    lambda.parameters_tail src s p y ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      TailPost st toks src seeds p f s' r ⦄ := by
  unfold lambda.parameters_tail lambda.repeat_param_with_default
  step with repeat_wd_loop_step st toks src seeds hr he y f p hf hfitW hW
    (toks.val.length - p.val + 1) s ⟨alloc.vec.Vec.new NameDefaultPair, p⟩ []
    (by simp only []; scalar_tac) (Nat.le_refl _) hp
    (by unfold NdSeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r1, s1, g1, g2, g3⟩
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
      | InvalidSyntax o => exact fun acc => ev_star_err st src toks _ _ _ _ g3
      | TooDeep o => exact fun acc => none_star_here st src toks _ _ _ _ _ g3
      | TooLarge => exact g3
  | Continue q =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new NameDefaultPair).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    have hqlt : q.«end».val < toks.val.length := by
      rcases c3 with h | h
      · rw [h]; exact hp
      · exact solidEnd_lt he h
    step with optional_star_etc_spec st toks src seeds y f hf he q.«end» hqlt (hfitS _ c2) hS s1 g1
      (by rw [g2.1]; exact hml) c4 c5 as ⟨r2, s2, k1, k2, k3⟩
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y' => exact nomatch y'
      | Err e =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨k1, g2.trans k2, ?_⟩
        cases e with
        | InvalidSyntax o => exact fun acc => ev_star_ok st src toks _ _ _ _ _ _ _ c10 (k3 _)
        | TooDeep o => exact fun acc => none_star_after st src toks _ _ _ _ _ _ _ c10 (k3 _)
        | TooLarge => exact k3
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      obtain ⟨m1, m2, m3, m4, m5, m6, d, hd, hev⟩ := k3
      step*
      refine ⟨k1, g2.trans k2, ?_⟩
      simp only [TailPost]
      refine ⟨by scalar_tac, m2, ?_, m4, m5, ?_, acc', d, ?_, hd, fun acc => ?_⟩
      · rcases m3 with h | h
        · rcases c3 with h' | h'
          · exact Or.inl (by rw [h, h'])
          · exact Or.inr (by rw [h]; exact h')
        · exact Or.inr h
      · have := c1.1
        scalar_tac
      · rw [c6]
        exact c7.means.grow k2.2
      · exact ev_star_ok st src toks _ _ _ _ _ _ _ c10 (hev _)

end seedbed_python.parser
