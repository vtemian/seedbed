import Proofs.Parser.FastBinary
import Proofs.Parser.ExprStart
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.PrimaryExpression

open FastBinary

def NoPrefix (k : Option token.TokenKind) : Prop :=
  k ≠ some .KwAwait ∧ k ≠ some .KwNot ∧ k ≠ some .Plus ∧ k ≠ some .Minus ∧ k ≠ some .Tilde

def Delimiter (k : Option token.TokenKind) : Prop :=
  k = some .Comma ∨ k = some .Rpar ∨ k = some .Newline ∨ k = some .Rbrace ∨
    k = some .Rsqb ∨ k = some .Colon

private def CanPass (k : Option token.TokenKind) : Prop :=
  k = some .Equal ∨ Delimiter k

variable {src : List Nat} {toks : List Spec.Tok} {p q : Nat} {v : Spec.Node}

private theorem loop_advances (rd : Ans → Option Ans) (k e : Nat) (best : Ans)
    (he : p ≤ e) (hb : ∀ t q, best = .ok t q → p < q)
    (h : Spec.growLoop rd k best e = some (val v q)) : p < q := by
  induction k generalizing e best with
  | zero => simp [Spec.growLoop] at h
  | succ k ih =>
    rw [Spec.growLoop] at h
    cases hr : rd best with
    | none => simp [hr] at h
    | some r =>
      rw [hr, Option.bind_some] at h
      cases r with
      | error => cases h
      | fail | cutFail => exact hb _ q (Option.some.inj h)
      | ok t u =>
        simp only at h
        split at h
        · rename_i hu
          have hp := Nat.lt_of_le_of_lt he hu
          refine ih u _ hp.le ?_ h
          intro t' q' h'
          cases h'
          exact hp
        · exact hb _ q (Option.some.inj h)

private abbrev Single (src : List Nat) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node)
    (r : Spec.Rule) := SpecAns src toks r p (.matched (.node v) q)

private theorem grow {r : Spec.Rule} (hl : Spec.pythonGrammar.leftRec r = true)
    (hp : p < q) (hq : q ≤ toks.length)
    (h : Eventually (fun n => roundOf src toks r p n .fail) (val v q))
    (hs : ∀ n, roundOf src toks r p n (val v q) = roundOf src toks r p n .fail) :
    Single src toks p q v r := by
  refine specAns_of_loop (final := val v q) hl
    (loopAns_next _ h hp hq (loopAns_stop _ (r := val v q) ?_ (Nat.lt_irrefl _)))
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun n hn => (hs n).trans (hi n hn)⟩

private theorem binary (hd : CanPass (Spec.kindAt toks q)) (hp : p < q) (hq : q ≤ toks.length)
    (m : expression.BinaryLevel) (ha : Single src toks p q v (tighter m)) :
    Single src toks p q v (outer m) := by
  have hn : Pick (Spec.kindAt toks q) (operators m) none := by
    intro a ha'
    have h := operators_ok m a ha'
    rcases hd with h' | h' | h' | h' | h' | h' | h' <;>
      rw [h'] <;> intro he <;> simp [← Option.some.inj he, BinKind] at h
  refine grow (level_ok m).left hp hq ?_
    (fun n => stop_round src toks p (level_ok m) v q n (.inl hn))
  obtain ⟨i, hi⟩ := ev_run ha
  refine ⟨i, fun n h => head_exact src toks p (level_ok m) n (.matched (.node v) q)
    (hi n h) ?_⟩
  intro t q he
  cases he
  exact ⟨_, rfl⟩

private theorem no_pair (src : List Nat) (hd : CanPass (Spec.kindAt toks p)) (n : Nat) :
    Spec.run Spec.pythonGrammar src toks (n + 2) [] p .compare_op_bitwise_or_pair = some .fail := by
  let k := Spec.kindAt toks p
  have hn : k ≠ some .EqEqual ∧ k ≠ some .NotEqual ∧ k ≠ some .LessEqual ∧
      k ≠ some .Less ∧ k ≠ some .GreaterEqual ∧ k ≠ some .Greater ∧ k ≠ some .KwNot ∧
      k ≠ some .KwIn ∧ k ≠ some .KwIs := by
    rcases hd with h | h | h | h | h | h | h <;> simp [k, h]
  dsimp only [k] at hn
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := hn
  simp [Spec.run_succ, grammar_leftRec, Spec.Rule.leftRecursive, grammar_body, Spec.Rule.body,
    Spec.Body.compare_op_bitwise_or_pair, Spec.Body.eq_bitwise_or, Spec.Body.noteq_bitwise_or,
    Spec.Body.lte_bitwise_or, Spec.Body.lt_bitwise_or, Spec.Body.gte_bitwise_or, Spec.Body.gt_bitwise_or,
    Spec.Body.notin_bitwise_or, Spec.Body.in_bitwise_or, Spec.Body.isnot_bitwise_or,
    Spec.Body.is_bitwise_or, Spec.Body.rule, Spec.exec, Spec.execSeq, Spec.execChoice,
    Spec.ruleRes, Spec.seedFor, a, b, c, d, e, f, g, i, j]

private theorem following_token (h : CanPass (Spec.kindAt toks p)) :
    Spec.kindAt toks p ≠ some .DoubleStar ∧ Spec.kindAt toks p ≠ some .KwAnd ∧
    Spec.kindAt toks p ≠ some .KwOr ∧ Spec.kindAt toks p ≠ some .KwIf := by
  rcases h with hk | hk | hk | hk | hk | hk | hk <;> simp [hk]

macro "single_pass" : tactic => `(tactic|
  (unfold Spec.parseRule
   rw [Spec.run_succ]
   simp [grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body, Spec.Body.rule,
     Spec.Body.await_primary, Spec.Body.power, Spec.Body.factor, Spec.Body.comparison,
     Spec.Body.inversion, Spec.Body.conjunction, Spec.Body.disjunction, Spec.Body.expression,
     Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.Peg.isCut, Spec.ruleRes,
     Spec.iterate, Spec.plusRes, resOf, *] <;> rfl))

macro "single_pass_from " prev:term : tactic => `(tactic|
  (obtain ⟨i, hi⟩ := ev_run $prev
   have h := hi i le_rfl
   refine SpecAns.of_fuel (n := i + 1) ?_
   single_pass))

private theorem pass_single (hk : NoPrefix (Spec.kindAt toks p)) (hd : CanPass (Spec.kindAt toks q))
    (hPrimary : Single src toks p q v .primary) : Single src toks p q v .expression := by
  have hpq : p < q := by
    obtain ⟨i, hi⟩ := ev_run hPrimary
    have hr := hi (i + 1) (by scalar_tac)
    dsimp only at hr
    rw [run_leftRec src toks (r := .primary) rfl] at hr
    exact loop_advances _ _ _ .fail le_rfl (fun _ _ h => nomatch h) hr
  have hq : q ≤ toks.length := by
    rcases hd with h | h | h | h | h | h | h <;> exact (Spec.lt_of_kindAt h).le
  obtain ⟨hwa, hn, hp, hm, ht⟩ := hk
  obtain ⟨hpow, hand, hor, hif⟩ := following_token hd
  have hAwait : Single src toks p q v .await_primary := by single_pass_from hPrimary
  have hPower : Single src toks p q v .power := by single_pass_from hAwait
  have hFactor : Single src toks p q v .factor := by single_pass_from hPower
  have hTerm := binary hd hpq hq .Term hFactor
  have hSum := binary hd hpq hq .Sum hTerm
  have hShiftExpr := binary hd hpq hq .ShiftExpr hSum
  have hBitwiseAnd := binary hd hpq hq .BitwiseAnd hShiftExpr
  have hBitwiseXor := binary hd hpq hq .BitwiseXor hBitwiseAnd
  have hBitwiseOr : Single src toks p q v .bitwise_or := binary hd hpq hq .BitwiseOr hBitwiseXor
  have hCompare : Single src toks p q v .comparison := by
    obtain ⟨i, hi⟩ := ev_run hBitwiseOr
    have h := hi (i + 2) (by scalar_tac)
    have hcmp := no_pair src hd i
    refine SpecAns.of_fuel (n := i + 2 + 1) ?_
    single_pass
  have hInversion : Single src toks p q v .inversion := by single_pass_from hCompare
  have hConjunction : Single src toks p q v .conjunction := by single_pass_from hInversion
  have hDisjunction : Single src toks p q v .disjunction := by single_pass_from hConjunction
  single_pass_from hDisjunction

theorem pass (hk : NoPrefix (Spec.kindAt toks p)) (hd : Delimiter (Spec.kindAt toks q))
    (hPrimary : Single src toks p q v .primary) : Single src toks p q v .expression :=
  pass_single hk (.inr hd) hPrimary

theorem keyword_name (src : List Nat) (hn : Spec.kindAt toks p = some .Name)
    (he : Spec.kindAt toks (p + 1) = some .Equal) :
    SpecAns src toks .expression p (.matched (.node (.name .Load (Spec.tokSpan toks p))) (p + 1)) := by
  refine pass_single (by simp [NoPrefix, hn]) (.inl he) ?_
  refine grow (r := .primary) rfl (Nat.lt_succ_self p) (Spec.lt_of_kindAt he).le ?_
    (fun n => round_stops src toks .Primary p n _ _ (by simp [NoContinuation, he]))
  refine ⟨1, fun n h => ?_⟩
  obtain ⟨m, rfl, _⟩ := succ_of_le h
  simp [roundOf, val, Spec.run_succ, grammar_body, grammar_leftRec, Spec.Rule.leftRecursive,
    Spec.Rule.body, Spec.Body.primary, Spec.Body.atom, Spec.Body.rule, Spec.exec, Spec.execChoice,
    Spec.execSeq, Spec.seedFor, Spec.ruleRes, Spec.Peg.isCut, grammar_action, Spec.spineAction,
    Spec.atomAction, Spec.primaryAction, Spec.passOn, hn]

private theorem binary_exit (m : expression.BinaryLevel) {e : Option Ans} {n : Nat}
    (he : e = none ∨ e = some .error)
    (h : Spec.run Spec.pythonGrammar src toks n [] p (tighter m) = e) :
    Spec.run Spec.pythonGrammar src toks (n + 1) [] p (outer m) = e := by
  rw [run_leftRec src toks (level_ok m).left, Spec.growLoop,
    head_round src toks p (level_ok m) n, h]
  rcases he with rfl | rfl <;> rfl

macro "primary_exit " he:term " from " h:term : tactic => `(tactic|
  (rw [Spec.run_succ]
   simp [grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body, Spec.Body.rule,
     Spec.Body.await_primary, Spec.Body.power, Spec.Body.factor, Spec.Body.comparison,
     Spec.Body.inversion, Spec.Body.conjunction, Spec.Body.disjunction, Spec.Body.expression,
     Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.Peg.isCut, ($h), *]
   have hbad := $he
   rcases hbad with hb | hb <;> rw [hb] <;> rfl))

private theorem exit (hk : NoPrefix (Spec.kindAt toks p)) {e : Option Ans} {n : Nat}
    (he : e = none ∨ e = some .error)
    (h : Spec.run Spec.pythonGrammar src toks n [] p .primary = e) :
    Spec.run Spec.pythonGrammar src toks (n + 14) [] p .expression = e := by
  obtain ⟨hwa, hn, hp, hm, ht⟩ := hk
  have ha : Spec.run Spec.pythonGrammar src toks (n + 1) [] p .await_primary = e := by
    primary_exit he from h
  have hb : Spec.run Spec.pythonGrammar src toks (n + 2) [] p .power = e := by
    primary_exit he from ha
  have hc : Spec.run Spec.pythonGrammar src toks (n + 3) [] p .factor = e := by
    primary_exit he from hb
  have hd := binary_exit .Term he hc
  have hf := binary_exit .Sum he hd
  have hg := binary_exit .ShiftExpr he hf
  have hi := binary_exit .BitwiseAnd he hg
  have hj := binary_exit .BitwiseXor he hi
  have hk : Spec.run Spec.pythonGrammar src toks (n + 9) [] p .bitwise_or = e :=
    binary_exit .BitwiseOr he hj
  have hl : Spec.run Spec.pythonGrammar src toks (n + 10) [] p .comparison = e := by
    primary_exit he from hk
  have hm' : Spec.run Spec.pythonGrammar src toks (n + 11) [] p .inversion = e := by
    primary_exit he from hl
  have hn' : Spec.run Spec.pythonGrammar src toks (n + 12) [] p .conjunction = e := by
    primary_exit he from hm'
  have ho : Spec.run Spec.pythonGrammar src toks (n + 13) [] p .disjunction = e := by
    primary_exit he from hn'
  primary_exit he from ho

theorem error {nodes : View} {e : seedbed_python.error.ParseError} {f g : Nat} (hf : g ≤ f + 14)
    (hk : NoPrefix (Spec.kindAt toks p))
    (ha : Agrees src toks .primary p f nodes (.Err e)) :
    Agrees src toks .expression p g nodes (.Err e) := by
  match e, ha with
  | .InvalidSyntax _, ha =>
    obtain ⟨i, hi⟩ := ev_run ha
    refine SpecAns.of_fuel (n := i + 14) ?_
    rw [Spec.parseRule, exit hk (.inr rfl) (hi i le_rfl)]
    rfl
  | .TooDeep _, ha =>
    refine parseRule_none_le src toks (r := .expression) (p := p) hf ?_
    rw [Spec.parseRule, exit hk (.inl rfl) (run_none_of_parseRule ha)]
    rfl
  | .TooLarge, ha => exact ha

end seedbed_python.parser.PrimaryExpression

namespace seedbed_python.parser

open PrimaryExpression

private def SkippedPrefix (k : token.TokenKind) : Prop :=
  k = .KwAwait ∨ k = .KwNot ∨ k = .Plus ∨ k = .Minus ∨ k = .Tilde

private theorem at_prefix_kind (s : Parser) (pos : Usize) (k : token.TokenKind) (hk : SkippedPrefix k) :
    parser.«at» s pos k ⦃ b => b = true ↔ Spec.kindAt (specToks s.tokens) pos.val = some k ⦄ := by
  refine WP.spec_mono (at_kind_spec s pos k ?_) ?_
  · intro k'
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases k' <;>
      simp [token.TokenKind.read_discriminant]
  · intro b hb
    constructor
    · intro h
      obtain ⟨hl, he⟩ := hb.mp h
      exact kindAt_of_at _ s _ _ rfl hl he
    · intro h
      by_contra hn
      exact kindAt_of_not_at _ s _ _ rfl (fun h' => hn (hb.mpr h')) h

private theorem skip_prefix (s : Parser) (pos : Usize) (k : token.TokenKind)
    {P : Prop} {rest : Result Bool} (hk : SkippedPrefix k) (hr : rest ⦃ b => b = true → P ⦄) :
    (do let b ← parser.«at» s pos k
        if b then ok false else rest)
    ⦃ b => b = true → Spec.kindAt (specToks s.tokens) pos.val ≠ some k ∧ P ⦄ := by
  step with at_prefix_kind s pos k hk as ⟨b, hb⟩
  split
  · simp
  · rename_i hn
    exact WP.spec_mono hr fun _ h h' => ⟨fun h'' => hn (hb.mpr h''), h h'⟩

@[step]
theorem can_try_primary_spec (s : Parser) (pos x : Usize) :
    expression.can_try_primary s pos x ⦃ b => b = true →
      16 ≤ x.val ∧ NoPrefix (Spec.kindAt (specToks s.tokens) pos.val) ⦄ := by
  unfold expression.can_try_primary
  split
  · refine WP.spec_mono (P₀ := fun b => b = true →
      NoPrefix (Spec.kindAt (specToks s.tokens) pos.val)) ?_ ?_
    · unfold NoPrefix
      refine skip_prefix s pos .KwAwait (by simp [SkippedPrefix]) ?_
      refine skip_prefix s pos .KwNot (by simp [SkippedPrefix]) ?_
      refine skip_prefix s pos .Plus (by simp [SkippedPrefix]) ?_
      refine skip_prefix s pos .Minus (by simp [SkippedPrefix]) ?_
      step with at_prefix_kind s pos .Tilde (by simp [SkippedPrefix]) as ⟨b, hb⟩
      exact fun h h' => of_decide_eq_true h (hb.mpr h')
    · exact fun _ h h' => ⟨by scalar_tac, h h'⟩
  · simp

private theorem at_single (s : Parser) (pos : Usize) (k : token.TokenKind)
    (hk : Delimiter (some k)) :
    parser.«at» s pos k ⦃ b => b = true → Spec.kindAt (specToks s.tokens) pos.val = some k ⦄ := by
  have he : ∀ k' : token.TokenKind, k'.read_discriminant = k.read_discriminant ↔ k' = k := by
    intro k'
    simp only [Delimiter, Option.some.injEq] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases k' <;> simp [token.TokenKind.read_discriminant]
  apply WP.spec_mono (at_kind_spec s pos k he)
  intro b hb h
  obtain ⟨hl, he⟩ := hb.mp h
  exact kindAt_of_at _ s _ _ rfl hl he

private theorem at_or (s : Parser) (pos : Usize) (k : token.TokenKind) (P : Prop)
    (rest : Result Bool) (hk : Delimiter (some k))
    (hr : rest ⦃ b => b = true → P ⦄) :
    (do let b ← parser.«at» s pos k
        if b then ok true else rest)
    ⦃ b => b = true → Spec.kindAt (specToks s.tokens) pos.val = some k ∨ P ⦄ := by
  step with at_single s pos k hk as ⟨b, hb⟩
  split
  · simp only [WP.spec_ok]
    exact fun _ => .inl (hb (by assumption))
  · exact WP.spec_mono hr fun _ h h' => .inr (h h')

@[step]
theorem ends_expression_spec (s : Parser) (pos : Usize) :
    expression.ends_expression s pos ⦃ b => b = true →
      Delimiter (Spec.kindAt (specToks s.tokens) pos.val) ⦄ := by
  unfold expression.ends_expression Delimiter
  refine at_or s pos .Comma _ _ (by simp [Delimiter]) ?_
  refine at_or s pos .Rpar _ _ (by simp [Delimiter]) ?_
  refine at_or s pos .Newline _ _ (by simp [Delimiter]) ?_
  refine at_or s pos .Rbrace _ _ (by simp [Delimiter]) ?_
  refine at_or s pos .Rsqb _ _ (by simp [Delimiter]) ?_
  exact at_single s pos .Colon (by simp [Delimiter])

@[step]
theorem closing_delimiter_spec (s : Parser) (pos x : Usize) :
    expression.closing_delimiter s pos x ⦃ b => b = true →
      ExprStart.Blocked (specToks s.tokens) pos.val ⦄ := by
  unfold expression.closing_delimiter
  split
  · refine WP.spec_mono (P₀ := fun b => b = true →
      Spec.kindAt (specToks s.tokens) pos.val = some .Rpar ∨
      Spec.kindAt (specToks s.tokens) pos.val = some .Rsqb ∨
      Spec.kindAt (specToks s.tokens) pos.val = some .Rbrace) ?_ ?_
    · refine at_or s pos .Rpar _ _ (by simp [Delimiter]) ?_
      refine at_or s pos .Rsqb _ _ (by simp [Delimiter]) ?_
      exact at_single s pos .Rbrace (by simp [Delimiter])
    · intro b h hb
      rcases h hb with hk | hk | hk <;> exact ⟨_, hk, rfl⟩
  · simp

end seedbed_python.parser
