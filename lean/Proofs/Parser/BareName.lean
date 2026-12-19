import Proofs.Parser.StopGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem bare_t_primary {src : List Nat} {toks : List Spec.Tok} {p : Nat}
    (hn : Spec.kindAt toks p = some .Name) (hc : NoContinuation toks .Primary (p + 1)) :
    Spec.run Spec.pythonGrammar src toks 2 [] p .t_primary = some .fail := by
  obtain ⟨hd, hp, hs⟩ := hc
  simp [Spec.run_succ, grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body,
    Spec.Body.t_primary, Spec.Body.t_lookahead, Spec.Body.atom, Spec.Body.rule, Spec.exec,
    Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.ruleRes, Spec.growLoop, Spec.aheadRes,
    Spec.Peg.isCut, hn, hd, hp, hs]

@[step]
theorem bare_name_spec (s : Parser) (pos x : Usize) :
    target.bare_name s pos x ⦃ b => b = true → 32 < x.val ∧
      Spec.kindAt (specToks s.tokens) pos.val = some .Name ∧
      NoContinuation (specToks s.tokens) .Primary (pos.val + 1) ⦄ := by
  unfold target.bare_name
  split
  · step with at_kind_spec s pos .Name kind_name as ⟨b, hb⟩
    split
    · obtain ⟨hlt, hk⟩ := hb.mp ‹b = true›
      step as ⟨i, hi⟩
      apply WP.spec_mono (stop_growth_spec s .Primary pos i)
      intro v hv h
      have hc := (hv h).2
      rw [hi] at hc
      exact ⟨by scalar_tac, kindAt_of_at s.tokens s pos.val .Name rfl hlt hk, hc⟩
    · simp
  · simp

end seedbed_python.parser
