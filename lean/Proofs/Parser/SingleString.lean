import Proofs.Parser.StringsTemplate
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.SingleLiteral

variable {src : List Nat} {toks : List Spec.Tok} {p : Nat}

def literal (src : List Nat) (toks : List Spec.Tok) (p : Nat) : Spec.Node :=
  .constant (Spec.stringKind src (Spec.tokSpan toks p)) (Spec.tokSpan toks p)

theorem one (hk : Spec.kindAt toks p = some .String) :
    Spec.parseRule Spec.pythonGrammar src toks 1 .string p =
      some (.matched (.node (literal src toks p)) (p + 1)) := by
  simp [Spec.parseRule, Spec.run_succ, grammar_body, grammar_leftRec, Spec.Rule.leftRecursive,
    Spec.Rule.body, Spec.Body.string, Spec.Body.rule, Spec.exec, Spec.execChoice, Spec.execSeq,
    Spec.ruleRes, hk, string_action, literal, Spec.Res.outcome]

theorem many (hk : Spec.kindAt toks p = some .String)
    (hs : Spec.kindAt toks (p + 1) ≠ some .String)
    (hf : Spec.kindAt toks (p + 1) ≠ some .FstringStart) :
    Spec.parseRule Spec.pythonGrammar src toks 2 .strings p =
      some (.matched (.node (literal src toks p)) (p + 1)) := by
  have hp := Spec.lt_of_kindAt hk
  obtain ⟨n, hn⟩ : ∃ n, toks.length = n + 1 := ⟨toks.length - 1, by scalar_tac⟩
  simp [Spec.parseRule, Spec.run_succ, grammar_body, grammar_leftRec, Spec.Rule.leftRecursive,
    Spec.Rule.body, Spec.Body.strings, Spec.Body.fstring, Spec.Body.string, Spec.Body.rule,
    Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.ruleRes, Spec.iterate, Spec.plusRes,
    hk, hs, hf, hn, string_action, strings_actions, Spec.concatenateStrings, Spec.altNodes,
    Spec.isJoined, literal, Spec.Res.outcome]

theorem agrees {x : Usize} {nodes : View} {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.kindAt toks p = some .String)
    (hs : Spec.kindAt toks (p + 1) ≠ some .String)
    (hf : Spec.kindAt toks (p + 1) ≠ some .FstringStart)
    (ha : Agrees src toks .string p (x.val / 2) nodes r) :
    Agrees src toks .strings p ((x.val + 1) / 2) nodes r := by
  have ha1 := SpecAns.of_fuel (one (src := src) hk)
  match r, ha with
  | .Ok none, ha => nomatch ha1.unique ha
  | .Ok (some hit), ha =>
    obtain ⟨v, h, hm⟩ := ha
    obtain ⟨hv, he⟩ := Spec.Outcome.matched.inj (h.unique ha1)
    exact ⟨v, by rw [he, Spec.Value.node.inj hv]; exact SpecAns.of_fuel (many hk hs hf), hm⟩
  | .Err (.InvalidSyntax _), ha => nomatch ha1.unique ha
  | .Err (.TooDeep _), ha =>
    have hz : x.val / 2 < 1 := by
      by_contra hn
      have h := Spec.parseRule_mono src toks (m := x.val / 2) _ (by scalar_tac) (one hk)
      simp [Agrees, h] at ha
    refine parseRule_none_le src toks (m := 1) (by scalar_tac) ?_
    rfl
  | .Err .TooLarge, ha => exact ha

theorem guard (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) :
    string.single_string s pos ⦃ b => b = true →
      Spec.kindAt (specToks toks) pos.val = some .String ∧
      Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .String ∧
      Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .FstringStart ⦄ := by
  unfold string.single_string
  step with at_kind_spec s pos .String kind_string as ⟨b, hb⟩
  split
  · obtain ⟨hl, hk⟩ := hb.mp (by assumption)
    have h := kindAt_of_at toks s pos.val _ hg.1 hl hk
    have hp := Spec.lt_of_kindAt h
    simp only [specToks, List.length_map] at hp
    have hlen := hr.2.1
    step as ⟨i, hi⟩
    step with at_kind_spec s i .String kind_string as ⟨b1, hb1⟩
    split
    · simp
    · rename_i hn
      have hs := kindAt_of_not_at toks s i.val _ hg.1 (fun h' => hn (hb1.mpr h'))
      have hf : ∀ k : token.TokenKind,
          k.read_discriminant = token.TokenKind.FstringStart.read_discriminant ↔ k = .FstringStart := by
        intro k
        cases k <;> simp [token.TokenKind.read_discriminant]
      step with at_kind_spec s i .FstringStart hf as ⟨b2, hb2⟩
      intro h'
      rw [← hi]
      exact ⟨h, hs, kindAt_of_not_at toks s i.val _ hg.1
        (fun h'' => of_decide_eq_true h' (hb2.mpr h''))⟩
  · simp

end seedbed_python.parser.SingleLiteral
