import Proofs.Parser.Step
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.ExprStart

def starts : token.TokenKind → Bool
  | .Name | .KwTrue | .KwFalse | .KwNone | .String | .FstringStart | .TstringStart
  | .Number | .Lpar | .Lsqb | .Lbrace | .Ellipsis | .KwLambda | .KwNot | .KwAwait
  | .Plus | .Minus | .Tilde | .Star => true
  | _ => false

def Blocked (toks : List Spec.Tok) (p : Nat) : Prop :=
  ∃ k, Spec.kindAt toks p = some k ∧ starts k = false

def IsExpression : Spec.Rule → Bool
  | .assignment | .star_targets | .star_target | .target_with_star_atom | .star_atom
  | .single_target | .single_subscript_attribute_target | .t_primary | .star_expressions
  | .star_expression | .expression | .disjunction | .conjunction | .inversion | .comparison
  | .bitwise_or | .bitwise_xor | .bitwise_and | .shift_expr | .sum | .term | .factor
  | .power | .await_primary | .primary | .atom | .lambdef => true
  | _ => false

abbrev Peg := Spec.Peg Spec.Rule

mutual

def covered (r : Spec.Rule) (e : Peg) : Bool :=
  match e with
  | .tok k => starts k
  | .ref n => (decide (n = r) && Spec.pythonGrammar.leftRec r) ||
      (IsExpression n && decide (rank n < rank r))
  | .seq (a :: _) => covered r a
  | .choice es => allCovered r es
  | .plus a | .ahead a => covered r a
  | _ => false
termination_by structural e

def allCovered (r : Spec.Rule) (es : List Peg) : Bool :=
  match es with
  | [] => true
  | e :: tail => covered r e && allCovered r tail
termination_by structural es

end

theorem covers (r : Spec.Rule) (hr : IsExpression r = true) :
    covered r (Spec.pythonGrammar.body r) = true := by
  cases r <;> first | contradiction | rfl

abbrev Seeds := Spec.Seeds Spec.Rule Spec.Value

def OnlyFail (seeds : Seeds) : Prop := ∀ seed ∈ seeds, seed.2.2 = .fail

theorem seed (seeds : Seeds) (r : Spec.Rule) (p : Nat) (hs : OnlyFail seeds) :
    Spec.seedFor seeds r p = none ∨ Spec.seedFor seeds r p = some .fail := by
  induction seeds with
  | nil => exact Or.inl rfl
  | cons h t ih =>
    rcases h with ⟨a, i, v⟩
    have e : v = .fail := hs _ (List.mem_cons_self ..)
    subst e
    unfold Spec.seedFor
    split
    · exact Or.inr rfl
    · exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))

theorem kept (seeds : Seeds) (r : Spec.Rule) (hs : OnlyFail seeds) :
    OnlyFail (Spec.pythonGrammar.keep r seeds) := by
  unfold Spec.Grammar.keep
  split
  · intro h hh
    contradiction
  · intro h hh
    exact hs h (List.mem_filter.mp hh).1

section

variable (src : List Nat) (toks : List Spec.Tok) (p : Nat)
  (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Seeds) (r : Spec.Rule)

mutual

theorem miss
  (hk : Blocked toks p) (hs : OnlyFail seeds)
  (hl : Spec.pythonGrammar.leftRec r = true → Spec.seedFor seeds r p = some .fail)
  (hc : ∀ n, IsExpression n = true → rank n < rank r → call p n = some .fail)
  (e : Peg) (h : covered r e = true) :
    Spec.exec src toks call seeds e p = some .fail := by
  cases e with
  | tok k =>
    obtain ⟨k', h1, h2⟩ := hk
    have hh : k' ≠ k := fun he => by subst he; exact Bool.false_ne_true (h2.symm.trans h)
    simp [Spec.exec, h1, hh]
  | ref n =>
    rw [Spec.exec]
    simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, h⟩ | ⟨hn, hr⟩
    · rw [hl h]
    · rcases seed seeds n p hs with he | he <;> rw [he]
      exact hc n hn hr
  | seq es =>
    cases es with
    | nil => contradiction
    | cons a rest =>
      rw [Spec.exec, Spec.execSeq, miss hk hs hl hc a h]
      rfl
  | choice es => rw [Spec.exec]; exact missChoice hk hs hl hc es h 0
  | plus a =>
    rw [Spec.exec, Spec.iterate]
    simp only [miss hk hs hl hc a h]
    rfl
  | ahead a =>
    rw [Spec.exec, miss hk hs hl hc a h]
    rfl
  | _ => contradiction
termination_by structural e

theorem missChoice
  (hk : Blocked toks p) (hs : OnlyFail seeds)
  (hl : Spec.pythonGrammar.leftRec r = true → Spec.seedFor seeds r p = some .fail)
  (hc : ∀ n, IsExpression n = true → rank n < rank r → call p n = some .fail)
  (es : List Peg) (h : allCovered r es = true) (i : Nat) :
    Spec.execChoice src toks call seeds es i p = some .fail := by
  cases es with
  | nil => rfl
  | cons e tail =>
    simp only [allCovered, Bool.and_eq_true] at h
    rw [Spec.execChoice, miss hk hs hl hc e h.1, Option.bind_some]
    exact missChoice hk hs hl hc tail h.2 (i + 1)
termination_by structural es

end

end

theorem run_fail (src : List Nat) (toks : List Spec.Tok) (p : Nat) (hk : Blocked toks p)
    (n : Nat) (seeds : Seeds) (hs : OnlyFail seeds) (r : Spec.Rule) (hr : IsExpression r = true)
    (hn : rank r < n) :
    Spec.run Spec.pythonGrammar src toks n seeds p r = some .fail := by
  induction n generalizing seeds r with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    have hkept := kept seeds r hs
    have hcall (s : Seeds) (h : OnlyFail s) (a : Spec.Rule) (ha : IsExpression a = true)
        (hp : rank a < rank r) :
        Spec.run Spec.pythonGrammar src toks n s p a = some .fail :=
      ih s h a ha (Nat.lt_of_lt_of_le hp (Nat.lt_succ_iff.mp hn))
    rw [Spec.run_succ]
    split
    · rename_i hl
      have hh : OnlyFail ((r, p, .fail) :: Spec.pythonGrammar.keep r seeds) := by
        intro a he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hkept _ he
      have h := miss src toks p _ _ r hk hh (fun _ => by simp [Spec.seedFor])
        (hcall _ hh) _ (covers r hr)
      rw [Spec.growLoop]
      simp only [h]
      rfl
    · rename_i hl
      rw [miss src toks p _ _ r hk hkept (fun h => False.elim (hl h))
        (hcall _ hkept) _ (covers r hr)]
      rfl

theorem fail (src : List Nat) (toks : List Spec.Tok) (p : Nat) (r : Spec.Rule)
    (h : Blocked toks p) (hr : IsExpression r = true) :
    Spec.run Spec.pythonGrammar src toks (rank r + 1) [] p r = some .fail :=
  run_fail src toks p h _ _ (by intro a ha; contradiction) r hr (Nat.lt_succ_self _)

end seedbed_python.parser.ExprStart

namespace seedbed_python.parser

@[step]
theorem cannot_start_expression_spec (s : Parser) (pos x : Usize) :
    cannot_start_expression s pos x ⦃ b => b = true → ExprStart.Blocked (specToks s.tokens) pos.val ⦄ := by
  unfold cannot_start_expression
  split
  · simp
  · dsimp only
    split
    · simp
    · have hp : pos.val < s.tokens.val.length := by scalar_tac
      step as ⟨t, ht⟩
      have hk : Spec.kindAt (specToks s.tokens) pos.val = some t.kind := by
        rw [kindAt_specToks]
        simp [hp, ht]
      generalize t.kind = k at hk ⊢
      cases k <;> simp [ExprStart.Blocked, hk, ExprStart.starts]

end seedbed_python.parser
