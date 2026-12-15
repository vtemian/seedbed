import Proofs.Parser.ParamParamsSolid
import Proofs.Parser.LambdaParamsMake
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def dp_FinishPost (toks : alloc.vec.Vec token.Token) (s : Parser) (start e : Usize)
    (h1 : start.val < toks.val.length) (h2 : e.val - 1 < toks.val.length) (mk : Spec.Span → Spec.Node)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧ ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨
    ∃ id, r = .Ok (some ⟨id, e⟩) ∧ id.val < s'.arena.nodes.val.length ∧
      Means (viewOf s') id (mk (specSpan ⟨(toks.val[start.val]'h1).range.start,
        (toks.val[e.val - 1]'h2).range.«end»⟩)))

theorem dp_finish_parameters_means (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : action.ArgumentParts) (start e : Usize) (hg : Good toks s) (hr : Room toks)
    (hlt : start.val < e.val) (he : e.val ≤ toks.val.length) (hs : partsSz parts + start.val ≤ e.val)
    (wo plainS pl : List Spec.Node) (psS prs : List (Spec.Node × Option Spec.Node))
    (vaN : Option Spec.Node) (kwo : List (Spec.Node × Option Spec.Node)) (kwN : Option Spec.Node)
    (hw : MeansAll (viewOf s) parts.slash_without_default.val wo)
    (hsl : SlashMeans (viewOf s) parts.slash_with_default plainS psS)
    (hpl : MeansAll (viewOf s) parts.plain_names.val pl)
    (hpr : MeansPairs (viewOf s) parts.names_with_default.val prs)
    (hst : StarMeansV (viewOf s) parts.star_etc vaN kwo kwN) :
    parameter.finish_parameters s parts start e ⦃ r s' =>
      dp_FinishPost toks s start e (by scalar_tac) (by scalar_tac)
        (fun sp => .arguments (wo ++ plainS ++ Spec.namesOf psS) (pl ++ Spec.namesOf prs) vaN
          (Spec.namesOf kwo) (kwo.map (fun p => p.2)) kwN (Spec.defaultsOf psS ++ Spec.defaultsOf prs) sp)
        r s' ⦄ := by
  unfold parameter.finish_parameters
  step with make_arguments_means toks s parts start e hg hr hlt he hs wo plainS pl psS prs vaN kwo kwN hw hsl
    hpl hpr hst as ⟨r1, s1, hP⟩
  obtain ⟨h1, h2, h3, h4⟩ := hP
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain ⟨hh, hbig⟩ | ⟨id, hid, _⟩ := h4
      · obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨h1, h2, h3, Or.inl ⟨by simpa [resErr] using hh, hbig⟩⟩
      · exact absurd hid (by simp)
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    step as ⟨r2, hr2⟩
    subst hr2
    rcases h4 with ⟨hh, hbig⟩ | ⟨id, hid, hlt', hm⟩
    · cases hh
    · cases hid
      exact ⟨h1, h2, h3, Or.inr ⟨val, rfl, hlt', hm⟩⟩

end seedbed_python.parser
