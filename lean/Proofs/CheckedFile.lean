import Proofs.CheckedFileChain
import Proofs.Parser.File
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def CheckedAgrees (source : Slice U8) (tokens : Slice token.Token) :
    core.result.Result tree.Tree error.ParseError → Prop
  | .Ok t => ∃ ns e,
      (∃ n₀, ∀ n, n₀ ≤ n →
        Spec.parseFile (specSrc source) (tokens.val.map specTok) n =
          some (.matched (.node (.module ns)) e)) ∧
      Means (treeView t) t.root (.module ns) ∧ t.root.val < t.nodes.val.length ∧
      0 < e ∧ e ≤ ((tokens.val.map specTok).filter Spec.isSignificant).length ∧
      ((tokens.val.map specTok).filter Spec.isSignificant)[e - 1]?.map (·.kind) =
        some .EndOfFile ∧
      Spec.check (specSrc source) (sigToks tokens) (.module ns) = none
  | .Err (.InvalidSyntax _) =>
      (∃ n₀, ∀ n, n₀ ≤ n →
        Spec.parseFile (specSrc source) (tokens.val.map specTok) n = some .noMatch ∨
        Spec.parseFile (specSrc source) (tokens.val.map specTok) n = some .error) ∨
      (∃ ns e, (∃ n₀, ∀ n, n₀ ≤ n →
        Spec.parseFile (specSrc source) (tokens.val.map specTok) n =
          some (.matched (.node (.module ns)) e)) ∧
        Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none)
  | .Err (.TooDeep _) =>
      Spec.parseFile (specSrc source) (tokens.val.map specTok) (MAX_DEPTH.val / 2) = none
  | .Err .TooLarge => True

theorem parse_checked_correct (source : Slice U8)
    (tokens : Slice token.Token) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max) :
    check.parse_checked source tokens ⦃ r => CheckedAgrees source tokens r ⦄ := by
  unfold check.parse_checked
  step with parse_tracked_correct source tokens h32 hlen as ⟨r0, h0⟩
  cases r0 with
  | Ok pair =>
    obtain ⟨t, scan⟩ := pair
    obtain ⟨⟨ns, e, hp, hm, hr, he0, he1, he2⟩, hsafe⟩ := h0
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    step with check_parsed_correct h32 source tokens t scan ns hm hsafe as ⟨r1, h1⟩
    cases r1 with
    | Ok u =>
      cases u
      step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      have hn : ¬ (Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none) :=
        h1.1.1 rfl
      simp only [WP.spec_ok]
      exact ⟨ns, e, hp, hm, hr, he0, he1, he2, not_not.mp hn⟩
    | Err e' =>
      step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_spec as ⟨r, hr'⟩
      subst hr'
      have hb : Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none := by
        intro hn
        have := h1.1.2 (fun h => h hn)
        cases this
      obtain ⟨o, rfl⟩ := h1.2 e' rfl
      exact Or.inr ⟨ns, e, hp, hb⟩
  | Err e =>
    step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
    subst hcf
    step with from_residual_spec as ⟨r, hr'⟩
    subst hr'
    cases e with
    | InvalidSyntax o => exact Or.inl h0
    | TooDeep o => exact h0
    | TooLarge => trivial

end seedbed_python.checkpass
