import Proofs.Parser.Assign
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def roundOf (src : List Nat) (toks : List Spec.Tok) (r : Spec.Rule) (p : Nat) :
    Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value) :=
  fun n b => (Spec.exec src toks (Spec.run Spec.pythonGrammar src toks n [(r, p, b)]) [(r, p, b)]
    (Spec.pythonGrammar.body r) p).map (Spec.ruleRes Spec.pythonGrammar src toks r p)

def NoContinuation (toks : List Spec.Tok) (m : Memoized) (e : Nat) : Prop :=
  match m with
  | .Primary => Spec.kindAt toks e ≠ some .Dot ∧ Spec.kindAt toks e ≠ some .Lpar ∧
      Spec.kindAt toks e ≠ some .Lsqb
  | _ => False

def BinKind (k : token.TokenKind) : Prop :=
  k = .Plus ∨ k = .Minus ∨ k = .Star ∨ k = .Slash ∨ k = .DoubleSlash ∨ k = .Percent ∨ k = .At ∨
    k = .Vbar ∨ k = .Circumflex ∨ k = .Amper ∨ k = .LeftShift ∨ k = .RightShift

theorem kind_iff_bin (k k' : token.TokenKind) (hk' : BinKind k') :
    k.read_discriminant = k'.read_discriminant ↔ k = k' := by
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases k <;>
    simp [token.TokenKind.read_discriminant]

theorem at_bin_spec (s : Parser) (pos : Usize) (k : token.TokenKind) (hk : BinKind k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ :=
  at_kind_spec s pos k (fun k' => kind_iff_bin k' k hk)

private def GrowthKind (k : token.TokenKind) : Prop :=
  k = .Dot ∨ k = .Lpar ∨ k = .Lsqb

private theorem at_growth_spec (s : Parser) (pos : Usize) (k : token.TokenKind) (hk : GrowthKind k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ := by
  apply at_kind_spec
  intro k'
  rcases hk with rfl | rfl | rfl <;> cases k' <;> simp [token.TokenKind.read_discriminant]

private theorem stop_last (s : Parser) (e : Usize) (k : token.TokenKind) (hk : GrowthKind k) :
    (do let b ← parser.«at» s e k
        ok (decide (b ≠ true))) ⦃ b => b = true → Spec.kindAt (specToks s.tokens) e.val ≠ some k ⦄ := by
  step with at_growth_spec s e k hk as ⟨b, hb⟩
  exact fun hn => kindAt_of_not_at _ s e.val k rfl (fun h => of_decide_eq_true hn (hb.mpr h))

private theorem stop_next (s : Parser) (e : Usize) (k : token.TokenKind) (rest : Result Bool)
    (P : Prop) (hk : GrowthKind k) (hr : rest ⦃ b => b = true → P ⦄) :
    (do let b ← parser.«at» s e k
        if b then ok false else rest)
      ⦃ b => b = true → Spec.kindAt (specToks s.tokens) e.val ≠ some k ∧ P ⦄ := by
  step with at_growth_spec s e k hk as ⟨b, hb⟩
  split
  · simp
  · rename_i hn
    exact WP.spec_mono hr fun _ hp h =>
      ⟨kindAt_of_not_at _ s e.val k rfl (fun h' => hn (hb.mpr h')), hp h⟩

@[step]
theorem stop_growth_spec (s : Parser) (m : Memoized) (pos e : Usize) :
    stop_growth s m pos e ⦃ b => b = true → e ≠ pos ∧ NoContinuation (specToks s.tokens) m e.val ⦄ := by
  unfold stop_growth
  split
  · simp
  · rename_i hn
    cases m <;> simp [hn, NoContinuation]
    · refine stop_next s e .Dot _ _ (by simp [GrowthKind]) ?_
      refine stop_next s e .Lpar _ _ (by simp [GrowthKind]) ?_
      exact stop_last s e .Lsqb (by simp [GrowthKind])

private theorem primary_round_stops (src : List Nat) (toks : List Spec.Tok) (p n e : Nat)
    (t : Spec.PTree Spec.Value)
    (h : Spec.kindAt toks e ≠ some .Dot ∧ Spec.kindAt toks e ≠ some .Lpar ∧
      Spec.kindAt toks e ≠ some .Lsqb) :
    roundOf src toks .primary p n (.ok t e) = roundOf src toks .primary p n .fail := by
  obtain ⟨hd, hp, hs⟩ := h
  cases n with
  | zero =>
    simp [roundOf, grammar_body, Spec.Rule.body, Spec.Body.primary, Spec.Body.rule,
      Spec.exec, Spec.execSeq, Spec.execChoice, Spec.seedFor, Spec.Peg.isCut, Spec.run, hd]
  | succ n =>
    have hg : Spec.run Spec.pythonGrammar src toks (n + 1) [(.primary, p, .ok t e)] e .genexp =
        some .fail := by
      simp [Spec.run_succ, grammar_leftRec, Spec.Rule.leftRecursive, grammar_body, Spec.Rule.body,
        Spec.Body.genexp, Spec.Body.rule, Spec.exec, Spec.execSeq, Spec.execChoice, Spec.ruleRes, hp]
    have ha (b : Spec.Res Spec.Value) :
        Spec.run Spec.pythonGrammar src toks (n + 1) [(.primary, p, b)] p .atom =
          Spec.run Spec.pythonGrammar src toks (n + 1) [] p .atom :=
      Spec.run_drop src toks _ (by rfl) p
    simp [roundOf, grammar_body, Spec.Rule.body, Spec.Body.primary, Spec.Body.rule,
      Spec.exec, Spec.execSeq, Spec.execChoice, Spec.seedFor, Spec.Peg.isCut, hd, hp, hs, hg, ha]

theorem round_stops (src : List Nat) (toks : List Spec.Tok) (m : Memoized)
    (p n e : Nat) (t : Spec.PTree Spec.Value) (h : NoContinuation toks m e) :
    roundOf src toks (specRule m) p n (.ok t e) = roundOf src toks (specRule m) p n .fail := by
  cases m <;> try exact False.elim h
  · exact primary_round_stops src toks p n e t h

end seedbed_python.parser
