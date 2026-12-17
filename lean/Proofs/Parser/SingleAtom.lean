import Proofs.Parser.FastBinary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.SingleAtom

open FastBinary

def Simple (k : Option token.TokenKind) : Prop :=
  k = some .Name ∨ k = some .Number ∨ k = some .KwTrue ∨ k = some .KwFalse ∨ k = some .KwNone

def Delimiter (k : Option token.TokenKind) : Prop :=
  k = some .Comma ∨ k = some .Rpar ∨ k = some .Newline ∨ k = some .Rbrace ∨
    k = some .Rsqb ∨ k = some .Colon

variable {src : List Nat} {toks : List Spec.Tok} {p : Nat} {v : Spec.Node}

private theorem first (src : List Nat) (h : Simple (Spec.kindAt toks p)) :
    ∃ v, Spec.run Spec.pythonGrammar src toks 1 [] p .atom = some (val v (p + 1)) := by
  rcases h with hk | hk | hk | hk | hk <;>
    simp [Spec.run_succ, grammar_leftRec, Spec.Rule.leftRecursive, grammar_body, Spec.Rule.body,
      Spec.Body.atom, Spec.Body.rule, Spec.exec, Spec.execSeq, Spec.execChoice, Spec.Peg.isCut,
      hk, Spec.aheadRes, Spec.ruleRes, val] <;> exact ⟨_, rfl⟩

private abbrev Single (src : List Nat) (toks : List Spec.Tok) (p : Nat) (v : Spec.Node)
    (r : Spec.Rule) := SpecAns src toks r p (.matched (.node v) (p + 1))

private theorem grow {r : Spec.Rule} (hl : Spec.pythonGrammar.leftRec r = true)
    (hq : p + 1 ≤ toks.length)
    (h : Eventually (fun n => roundOf src toks r p n .fail) (val v (p + 1)))
    (hs : ∀ n, roundOf src toks r p n (val v (p + 1)) = roundOf src toks r p n .fail) :
    Single src toks p v r := by
  refine specAns_of_loop (final := val v (p + 1)) hl
    (loopAns_next _ h (Nat.lt_succ_self _) hq (loopAns_stop _ (r := val v (p + 1)) ?_ (Nat.lt_irrefl _)))
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun n hn => (hs n).trans (hi n hn)⟩

private theorem primary (hd : Delimiter (Spec.kindAt toks (p + 1))) (hq : p + 1 ≤ toks.length)
    (ha : Single src toks p v .atom) : Single src toks p v .primary := by
  have hn : NoContinuation toks .Primary (p + 1) := by
    rcases hd with h | h | h | h | h | h <;> simp [NoContinuation, h]
  refine grow rfl hq ?_ (fun n => round_stops src toks .Primary p n _ _ hn)
  obtain ⟨i, hi⟩ := ev_run ha
  refine ⟨i, fun n h => ?_⟩
  have drop : Spec.run Spec.pythonGrammar src toks n [(.primary, p, .fail)] p .atom =
    Spec.run Spec.pythonGrammar src toks n [] p .atom := Spec.run_drop src toks _ (by rfl) p
  simp [roundOf, grammar_body, Spec.Rule.body, Spec.Body.primary, Spec.Body.rule,
    Spec.exec, Spec.execSeq, Spec.execChoice, Spec.seedFor, Spec.Peg.isCut, drop, hi n h, resOf]
  rfl

private theorem binary (hd : Delimiter (Spec.kindAt toks (p + 1))) (hq : p + 1 ≤ toks.length)
    (m : expression.BinaryLevel) (ha : Single src toks p v (tighter m)) :
    Single src toks p v (outer m) := by
  have hn : Pick (Spec.kindAt toks (p + 1)) (operators m) none := by
    intro a ha'
    have h := operators_ok m a ha'
    rcases hd with h' | h' | h' | h' | h' | h' <;>
      rw [h'] <;> intro he <;> simp [← Option.some.inj he, BinKind] at h
  refine grow (level_ok m).left hq ?_
    (fun n => stop_round src toks p (level_ok m) v (p + 1) n (.inl hn))
  obtain ⟨i, hi⟩ := ev_run ha
  refine ⟨i, fun n h => head_exact src toks p (level_ok m) n (.matched (.node v) (p + 1))
    (hi n h) ?_⟩
  intro t q he
  cases he
  exact ⟨_, rfl⟩

private theorem no_pair (src : List Nat) (hd : Delimiter (Spec.kindAt toks p)) (n : Nat) :
    Spec.run Spec.pythonGrammar src toks (n + 2) [] p .compare_op_bitwise_or_pair = some .fail := by
  let k := Spec.kindAt toks p
  have hn : k ≠ some .EqEqual ∧ k ≠ some .NotEqual ∧ k ≠ some .LessEqual ∧
      k ≠ some .Less ∧ k ≠ some .GreaterEqual ∧ k ≠ some .Greater ∧ k ≠ some .KwNot ∧
      k ≠ some .KwIn ∧ k ≠ some .KwIs := by
    rcases hd with h | h | h | h | h | h <;> simp [k, h]
  dsimp only [k] at hn
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := hn
  simp [Spec.run_succ, grammar_leftRec, Spec.Rule.leftRecursive, grammar_body, Spec.Rule.body,
    Spec.Body.compare_op_bitwise_or_pair, Spec.Body.eq_bitwise_or, Spec.Body.noteq_bitwise_or,
    Spec.Body.lte_bitwise_or, Spec.Body.lt_bitwise_or, Spec.Body.gte_bitwise_or, Spec.Body.gt_bitwise_or,
    Spec.Body.notin_bitwise_or, Spec.Body.in_bitwise_or, Spec.Body.isnot_bitwise_or,
    Spec.Body.is_bitwise_or, Spec.Body.rule, Spec.exec, Spec.execSeq, Spec.execChoice,
    Spec.ruleRes, Spec.seedFor, a, b, c, d, e, f, g, i, j]

private theorem first_token (h : Simple (Spec.kindAt toks p)) :
    Spec.kindAt toks p ≠ some .KwAwait ∧ Spec.kindAt toks p ≠ some .Plus ∧
    Spec.kindAt toks p ≠ some .Minus ∧ Spec.kindAt toks p ≠ some .Tilde ∧
    Spec.kindAt toks p ≠ some .KwNot := by
  rcases h with hk | hk | hk | hk | hk <;> simp [hk]

private theorem following_token (h : Delimiter (Spec.kindAt toks p)) :
    Spec.kindAt toks p ≠ some .DoubleStar ∧ Spec.kindAt toks p ≠ some .KwAnd ∧
    Spec.kindAt toks p ≠ some .KwOr ∧ Spec.kindAt toks p ≠ some .KwIf := by
  rcases h with hk | hk | hk | hk | hk | hk <;> simp [hk]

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

private theorem pass (hk : Simple (Spec.kindAt toks p)) (hd : Delimiter (Spec.kindAt toks (p + 1)))
    (ha : Single src toks p v .atom) : Single src toks p v .expression := by
  have hq : p + 1 ≤ toks.length := by
    rcases hk with h | h | h | h | h <;> exact Spec.lt_of_kindAt h
  obtain ⟨hwa, hp, hm, ht, hn⟩ := first_token hk
  obtain ⟨hpow, hand, hor, hif⟩ := following_token hd
  have hPrimary := primary hd hq ha
  have hAwait : Single src toks p v .await_primary := by single_pass_from hPrimary
  have hPower : Single src toks p v .power := by single_pass_from hAwait
  have hFactor : Single src toks p v .factor := by single_pass_from hPower
  have hTerm := binary hd hq .Term hFactor
  have hSum := binary hd hq .Sum hTerm
  have hShiftExpr := binary hd hq .ShiftExpr hSum
  have hBitwiseAnd := binary hd hq .BitwiseAnd hShiftExpr
  have hBitwiseXor := binary hd hq .BitwiseXor hBitwiseAnd
  have hBitwiseOr : Single src toks p v .bitwise_or := binary hd hq .BitwiseOr hBitwiseXor
  have hCompare : Single src toks p v .comparison := by
    obtain ⟨i, hi⟩ := ev_run hBitwiseOr
    have h := hi (i + 2) (by scalar_tac)
    have hcmp := no_pair src hd i
    refine SpecAns.of_fuel (n := i + 2 + 1) ?_
    single_pass
  have hInversion : Single src toks p v .inversion := by single_pass_from hCompare
  have hConjunction : Single src toks p v .conjunction := by single_pass_from hInversion
  have hDisjunction : Single src toks p v .disjunction := by single_pass_from hConjunction
  single_pass_from hDisjunction

theorem agrees {nodes : View} {r : Out} {f g : Nat} (hf : 1 ≤ f)
    (hk : Simple (Spec.kindAt toks p)) (hd : Delimiter (Spec.kindAt toks (p + 1)))
    (ha : Agrees src toks .atom p f nodes r) : Agrees src toks .expression p g nodes r := by
  obtain ⟨v, hv⟩ := first src hk
  have hr : Spec.parseRule Spec.pythonGrammar src toks 1 .atom p =
      some (.matched (.node v) (p + 1)) := by
    rw [Spec.parseRule, hv]
    rfl
  have hs := SpecAns.of_fuel hr
  match r, ha with
  | .Ok none, ha => exact nomatch hs.unique ha
  | .Ok (some hit), ⟨w, hw, hm⟩ =>
    obtain ⟨hwv, hq⟩ := Spec.Outcome.matched.inj (hs.unique hw)
    obtain rfl := Spec.Value.node.inj hwv
    exact ⟨v, hq ▸ pass hk hd hs, hm⟩
  | .Err (.InvalidSyntax _), ha => exact nomatch hs.unique ha
  | .Err (.TooDeep _), ha =>
    exact nomatch (Spec.parseRule_mono src toks _ hf hr).symm.trans ha
  | .Err .TooLarge, ha => exact ha

end seedbed_python.parser.SingleAtom

namespace seedbed_python.parser

open SingleAtom

private theorem at_single (s : Parser) (pos : Usize) (k : token.TokenKind)
    (hk : Simple (some k) ∨ Delimiter (some k)) :
    parser.«at» s pos k ⦃ b => b = true → Spec.kindAt (specToks s.tokens) pos.val = some k ⦄ := by
  have he : ∀ k' : token.TokenKind, k'.read_discriminant = k.read_discriminant ↔ k' = k := by
    intro k'
    simp only [Simple, Delimiter, Option.some.injEq] at hk
    rcases hk with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases k' <;> simp [token.TokenKind.read_discriminant]
  apply WP.spec_mono (at_kind_spec s pos k he)
  intro b hb h
  obtain ⟨hl, he⟩ := hb.mp h
  exact kindAt_of_at _ s _ _ rfl hl he

private theorem at_or (s : Parser) (pos : Usize) (k : token.TokenKind) (P : Prop)
    (rest : Result Bool) (hk : Simple (some k) ∨ Delimiter (some k))
    (hr : rest ⦃ b => b = true → P ⦄) :
    (do let b ← parser.«at» s pos k
        if b then ok true else rest)
    ⦃ b => b = true → Spec.kindAt (specToks s.tokens) pos.val = some k ∨ P ⦄ := by
  step with at_single s pos k hk as ⟨b, hb⟩
  split
  · simp only [WP.spec_ok]
    exact fun _ => .inl (hb (by assumption))
  · exact WP.spec_mono hr fun _ h h' => .inr (h h')

private def check_delimiter (s : Parser) (pos : Usize) : Result Bool := do
  let next ← pos + 1#usize
  let b1 ← parser.«at» s next .Comma
  if b1 then ok true else
    let b2 ← parser.«at» s next .Rpar
    if b2 then ok true else
      let b3 ← parser.«at» s next .Newline
      if b3 then ok true else
        let b4 ← parser.«at» s next .Rbrace
        if b4 then ok true else
          let b5 ← parser.«at» s next .Rsqb
          if b5 then ok true else parser.«at» s next .Colon

private theorem delimiter_spec (s : Parser) (pos : Usize) (hp : pos.val < s.tokens.val.length) :
    check_delimiter s pos ⦃ b => b = true →
      Delimiter (Spec.kindAt (specToks s.tokens) (pos.val + 1)) ⦄ := by
  unfold check_delimiter
  step as ⟨i, hi⟩
  rw [← hi]
  unfold Delimiter
  refine at_or s i .Comma _ _ (.inr (by simp [Delimiter])) ?_
  refine at_or s i .Rpar _ _ (.inr (by simp [Delimiter])) ?_
  refine at_or s i .Newline _ _ (.inr (by simp [Delimiter])) ?_
  refine at_or s i .Rbrace _ _ (.inr (by simp [Delimiter])) ?_
  refine at_or s i .Rsqb _ _ (.inr (by simp [Delimiter])) ?_
  exact at_single s i .Colon (.inr (by simp [Delimiter]))

private def Guard (s : Parser) (pos x : Usize) : Prop :=
  16 ≤ x.val ∧ Simple (Spec.kindAt (specToks s.tokens) pos.val) ∧
    Delimiter (Spec.kindAt (specToks s.tokens) (pos.val + 1))

private theorem guard_step (s : Parser) (pos x : Usize) (k : token.TokenKind)
    {rest : Result Bool} (hx : 16 ≤ x.val) (hk : Simple (some k))
    (hr : rest ⦃ b => b = true → Guard s pos x ⦄) :
    (do let b ← parser.«at» s pos k
        if b then check_delimiter s pos else rest)
    ⦃ b => b = true → Guard s pos x ⦄ := by
  step with at_single s pos k (.inl hk) as ⟨b, hb⟩
  split
  · have he := hb (by assumption)
    have hp := Spec.lt_of_kindAt he
    rw [specToks_length] at hp
    exact WP.spec_mono (delimiter_spec s pos hp) fun _ h h' => ⟨hx, by rw [he]; exact hk, h h'⟩
  · exact hr

@[step]
theorem single_atom_spec (s : Parser) (pos x : Usize) :
    expression.single_atom s pos x ⦃ b => b = true → 16 ≤ x.val ∧
      Simple (Spec.kindAt (specToks s.tokens) pos.val) ∧
      Delimiter (Spec.kindAt (specToks s.tokens) (pos.val + 1)) ⦄ := by
  unfold expression.single_atom
  by_cases h : x < 16#usize
  · rw [ite_eq_left h]
    simp
  · rw [ite_eq_right h]
    have hx : 16 ≤ x.val := by scalar_tac
    refine guard_step s pos x .Name hx (by simp [Simple]) ?_
    refine guard_step s pos x .Number hx (by simp [Simple]) ?_
    refine guard_step s pos x .KwTrue hx (by simp [Simple]) ?_
    refine guard_step s pos x .KwFalse hx (by simp [Simple]) ?_
    refine guard_step s pos x .KwNone hx (by simp [Simple]) ?_
    simp

end seedbed_python.parser
