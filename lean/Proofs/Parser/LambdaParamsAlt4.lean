import Proofs.Parser.LambdaParamsAct
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def paramsAlt4 : Spec.Peg Spec.Rule := passAlt .lambda_star_etc

theorem params_alt4 (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .lambda_parameters seeds pos.val)
    (hS : SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc x) :
    AltSpec st toks src seeds pos lambda.star_parameters x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n paramsAlt4) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .lambda_parameters pos.val nodes
        (.alt 4 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n paramsAlt4) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .lambda_star_etc).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .lambda_star_etc)
  rw [hF]
  unfold lambda.star_parameters
  step with hS seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err err =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases err with
      | InvalidSyntax o =>
        exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [tailRes, resOf]))
      | TooDeep o =>
        show (Spec.run _ _ _ f [] _ _).bind _ = none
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
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
        eventually_bind (ev_run g6) (eventually_const (fun n => by simp [tailRes, resOf]))⟩
    | some star =>
      simp only []
      obtain ⟨v, hsa, vo, kwo, ko, rfl, h1', h2', h3'⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      have hpl : pos.val ≤ (specToks toks).length := by simp [specToks]; scalar_tac
      have hlt : pos.val < star.«end».val := specAns_adv st _ _ .lambda_star_etc pos.val _ _ rfl hpl hsa
      have hse : action.empty_parts = ok ⟨alloc.vec.Vec.new tree.NodeId, none, alloc.vec.Vec.new tree.NodeId,
          alloc.vec.Vec.new NameDefaultPair, none⟩ := rfl
      simp only [hse, bind_ok]
      have hsz : starSz star.value + pos.val ≤ star.«end».val := h33.2
      step with params_finish st toks src s1 ⟨alloc.vec.Vec.new tree.NodeId, none, alloc.vec.Vec.new tree.NodeId,
          alloc.vec.Vec.new NameDefaultPair, some star.value⟩ pos star.«end» g1 hr hp hlt h32 g4
        (by simp [partsSz, slashOptSz, starOptSz, alloc.vec.Vec.new]; exact hsz) 4
        (.seq [.val (.starEtc vo kwo ko)]) [] [] [] [] []
        (.opt (some (.val (.starEtc vo kwo ko)))) ((params_action st _ _ _ _).2.2.2.2 _)
        (MeansAll.nil _) ⟨MeansAll.nil _, MeansPairs.nil _⟩ (MeansAll.nil _) (MeansPairs.nil _)
        ⟨vo, kwo, ko, rfl, h1', h2', h3'⟩ as ⟨r2, s2, k1, k2, k3, k4⟩
      refine ⟨k1, g2.trans k2, ?_⟩
      rcases k4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hq⟩
      · exact ⟨trivial, trivial, trivial, hbig⟩
      · refine ⟨⟨by scalar_tac, h32, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
          ⟨by rw [k3]; exact MemoCorrect.grow g5 k2.2, by rw [k3]; exact g7⟩,
          .seq [.val (.starEtc vo kwo ko)], ?_, hq⟩
        · exact g4.2.2
        · exact eventually_bind (ev_run hsa) (eventually_const (fun n => by simp [tailRes, resOf]))

end seedbed_python.parser
