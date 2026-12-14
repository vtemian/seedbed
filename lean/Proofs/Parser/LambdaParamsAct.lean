import Proofs.Parser.LambdaParamsTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem params_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat) :
    (∀ a b c d, (Spec.grammar st).action src toks .lambda_parameters p q
      (.alt 0 (.seq [.val (.nodes a), .list b, .list c, d])) =
        .node (Spec.argumentsNode (Spec.extra toks p q) a [] [] (Spec.nodesOf b) (Spec.pairsOf c) d)) ∧
    (∀ a ps b d, (Spec.grammar st).action src toks .lambda_parameters p q
      (.alt 1 (.seq [.val (.slashDefaults a ps), .list b, d])) =
        .node (Spec.argumentsNode (Spec.extra toks p q) [] a ps [] (Spec.pairsOf b) d)) ∧
    (∀ a b d, (Spec.grammar st).action src toks .lambda_parameters p q
      (.alt 2 (.seq [.list a, .list b, d])) =
        .node (Spec.argumentsNode (Spec.extra toks p q) [] [] [] (Spec.nodesOf a) (Spec.pairsOf b) d)) ∧
    (∀ a d, (Spec.grammar st).action src toks .lambda_parameters p q (.alt 3 (.seq [.list a, d])) =
        .node (Spec.argumentsNode (Spec.extra toks p q) [] [] [] [] (Spec.pairsOf a) d)) ∧
    (∀ d, (Spec.grammar st).action src toks .lambda_parameters p q (.alt 4 (.seq [d])) =
        .node (Spec.argumentsNode (Spec.extra toks p q) [] [] [] [] [] (.opt (some d)))) := by
  refine ⟨fun a b c d => ?_, fun a ps b d => ?_, fun a b d => ?_, fun a d => ?_, fun d => ?_⟩ <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParametersAction]

theorem params_finish (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s1 : Parser) (parts : action.ArgumentParts) (pos e : Usize) (hg : Good toks s1) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hlt : pos.val < e.val) (he : e.val ≤ toks.val.length)
    (hsol : SolidEnd toks e.val) (hs : partsSz parts + pos.val ≤ e.val) (i : Nat)
    (t : Spec.PTree Spec.Value) (wo plainS pl : List Spec.Node) (psS prs : List (Spec.Node × Option Spec.Node))
    (d : Spec.PTree Spec.Value)
    (hact : (Spec.grammar st).action (specSrc src) (specToks toks) .lambda_parameters pos.val e.val (.alt i t) =
      .node (Spec.argumentsNode (Spec.extra (specToks toks) pos.val e.val) wo plainS psS pl prs d))
    (hw : MeansAll (viewOf s1) parts.slash_without_default.val wo)
    (hsl : SlashMeans (viewOf s1) parts.slash_with_default plainS psS)
    (hpl : MeansAll (viewOf s1) parts.plain_names.val pl)
    (hpr : MeansPairs (viewOf s1) parts.names_with_default.val prs)
    (hst : StarMeans (viewOf s1) parts.star_etc d) :
    lambda.finish_parameters s1 parts pos e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        ActQ st (specSrc src) (specToks toks) .lambda_parameters pos.val (viewOf s') (.alt i t) ⟨id, e⟩) ⦄ := by
  obtain ⟨va, kw, ko, hv, hparts⟩ := hst.parts
  refine WP.spec_mono (finish_parameters_means toks s1 parts pos e hg hr hlt he hs wo plainS pl psS prs va kw ko
    hw hsl hpl hpr hv) ?_
  rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4⟩
  refine ⟨a1, a2, a3, ?_⟩
  rcases a4 with h | ⟨id, hid, hlt', hm⟩
  · exact Or.inl h
  · refine Or.inr ⟨id, hid, hlt', ?_⟩
    refine ⟨_, hact, ?_⟩
    have hx := extra_range toks pos.val e.val hp (by scalar_tac) (by scalar_tac) (by
      obtain ⟨h0, h1, h2⟩ := hsol
      exact h2)
    simp only [hx, Spec.argumentsNode, hparts]
    exact hm

end seedbed_python.parser
