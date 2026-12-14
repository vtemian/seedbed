import Proofs.Parser.StmtBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def BranchAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (kw : token.TokenKind) (pos f : Nat) (s' : Parser) :
    core.result.Result (Option (Hit compound.Branch)) error.ParseError → Prop
  | .Ok none => ∀ rest, Eventually (fun n => SQ st (specSrc src) (specToks toks) n
      (.tok kw :: .ref .named_expression :: .tok .Colon :: .ref .block :: rest) [] pos) .fail
  | .Ok (some hit) => ∃ tv e1 bs, Spec.kindAt (specToks toks) pos = some kw ∧
      SpecAns st (specSrc src) (specToks toks) .named_expression (pos + 1) (.matched (.node tv) e1) ∧
      Spec.kindAt (specToks toks) e1 = some .Colon ∧
      SpecAns st (specSrc src) (specToks toks) .block (e1 + 1) (.matched (.nodes bs) hit.«end».val) ∧
      Means (viewOf s') hit.value.test tv ∧ MeansAll (viewOf s') hit.value.body.val bs
  | .Err (.InvalidSyntax _) => ∀ rest, Eventually (fun n => SQ st (specSrc src) (specToks toks) n
      (.tok kw :: .ref .named_expression :: .tok .Colon :: .ref .block :: rest) [] pos) .error
  | .Err (.TooDeep _) => ∀ rest, SQ st (specSrc src) (specToks toks) f
      (.tok kw :: .ref .named_expression :: .tok .Colon :: .ref .block :: rest) [] pos = none
  | .Err .TooLarge => (viewOf s').Big

def BrOk (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    core.result.Result (Option (Hit compound.Branch)) error.ParseError → Prop
  | .Ok (some hit) => pos.val < hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
      NotEof toks hit.«end».val
  | .Ok none => True
  | .Err _ => True

theorem sq_ref_ok_none (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (t : Spec.PTree Spec.Value) (f : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) (.ok t e))
    (h : SQ st src toks f rest (acc ++ [t]) e = none) :
    SQ st src toks f (.ref N :: rest) acc q = none := by
  rw [SQ_ref]
  cases ha : Spec.run (Spec.grammar st) src toks f [] q N with
  | none => rfl
  | some a' =>
    rw [eventually_unique (mono_run st src toks q N) hev f ha]
    exact h

theorem branch_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (pos : Usize)
    (kw : token.TokenKind) (hkw : ∀ k', k'.read_discriminant = kw.read_discriminant ↔ k' = kw)
    (hkc : kw ≠ .EndOfFile)
    (hfitN : SeedsFit .named_expression seeds (pos.val + 1))
    (hfitB : ∀ e : Nat, pos.val < e → SeedsFit .block seeds e)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    ∀ s, Good toks s → pos.val < toks.val.length → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      compound.branch src s pos x kw ⦃ r s' => Good toks s' ∧ Grow s s' ∧ BrOk toks pos r ∧
        IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
          MemoSolid toks s'.memo.val) ∧ BranchAgree st toks src kw pos.val f s' r ⦄ := by
  intro s hg hp hml hm hms
  have ht := hg.1
  unfold compound.branch
  step with at_kind_spec s pos kw hkw as ⟨b0, hb0⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb0.mp hb
    have hk0 := kindAt_of_at toks s pos.val kw ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk hkc
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with hN seeds s i he (by rw [hi']; exact hfitN) hg (by rw [hi']; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
    rw [hi'] at a6
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        refine ⟨a1, a2, trivial, trivial, ?_⟩
        cases e with
        | InvalidSyntax o =>
          exact fun rest => ev_tok_yes st _ _ _ _ _ pos.val hk0
            (ev_ref_error st _ _ .named_expression _ _ _ (ev_run a6))
        | TooDeep o =>
          exact fun rest => sq_tok_none st _ _ _ _ _ _ _ hk0
            (ev_ref_none st _ _ .named_expression _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf a6)))
        | TooLarge => exact a6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit compound.Branch))›
        exact ⟨a1, a2, trivial, ⟨a5, a7⟩, fun rest => ev_tok_yes st _ _ _ _ _ pos.val hk0
          (ev_ref_fail st _ _ .named_expression _ _ _ (ev_run a6))⟩
      | some test =>
        simp only []
        obtain ⟨tv, hsa, hmv⟩ := a6
        obtain ⟨h31, h32, h33⟩ := a3
        step with at_kind_spec s1 test.«end» .Colon
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hn1
          obtain ⟨hlt1, hkk1⟩ := hb1.mp hn1
          have hk1 := kindAt_of_at toks s1 test.«end».val .Colon a1.1 hlt1 hkk1
          have hnext1 := next_lt_at he a1.1 hlt1 hkk1 (by simp)
          step as ⟨i1, hi1⟩
          step with hB seeds s1 i1 he (hfitB _ (by scalar_tac)) a1 (by scalar_tac)
            (by rw [a2.1]; exact hml) a5 a7 as ⟨r2, s2, h2⟩
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
          have hi1' : i1.val = test.«end».val + 1 := hi1
          rw [hi1'] at c6
          step as ⟨cf1, hcf1⟩
          cases cf1 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e =>
              simp only [unbranch] at hcf1
              subst hcf1
              step*
              obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
              refine ⟨c1, a2.trans c2, trivial, trivial, ?_⟩
              cases e with
              | InvalidSyntax o =>
                exact fun rest => ev_tok_yes st _ _ _ _ _ pos.val hk0
                  (ev_ref_ok st _ _ .named_expression _ _ _ _ _ (ev_run hsa)
                    (ev_tok_yes st _ _ _ _ _ _ hk1 (ev_ref_error st _ _ .block _ _ _ (ev_run c6))))
              | TooDeep o =>
                exact fun rest => sq_tok_none st _ _ _ _ _ _ _ hk0
                  (sq_ref_ok_none st _ _ .named_expression _ _ _ _ _ _ (ev_run hsa)
                    (sq_tok_none st _ _ _ _ _ _ _ hk1
                      (ev_ref_none st _ _ .block _ _ _ _
                        (run_none_of_parseRule (parseRule_none_le st _ _ hf c6)))))
              | TooLarge => exact c6
          | Continue val1 =>
            simp only [unbranch] at hcf1
            subst hcf1
            cases val1 with
            | none =>
              simp only []
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit compound.Branch))›
              exact ⟨c1, a2.trans c2, trivial, IfOk.and c5 c7, fun rest => ev_tok_yes st _ _ _ _ _ pos.val hk0
                (ev_ref_ok st _ _ .named_expression _ _ _ _ _ (ev_run hsa)
                  (ev_tok_yes st _ _ _ _ _ _ hk1 (ev_ref_fail st _ _ .block _ _ _ (ev_run c6))))⟩
            | some body =>
              simp only []
              obtain ⟨bs, hsb, hmb⟩ := c6
              obtain ⟨d1, d2, d3, d4⟩ := c3
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (some _)›
              refine ⟨c1, a2.trans c2, ⟨by scalar_tac, d2, c4⟩, IfOk.and c5 c7,
                tv, test.«end».val, bs, hk0, hsa, hk1, hsb, hmv.grow c2.2, hmb⟩
        · rename_i hn1
          have hk1 := kindAt_of_not_at toks s1 test.«end».val .Colon a1.1 (fun h => hn1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit compound.Branch))›
          exact ⟨a1, a2, trivial, IfOk.and a5 a7, fun rest => ev_tok_yes st _ _ _ _ _ pos.val hk0
            (ev_ref_ok st _ _ .named_expression _ _ _ _ _ (ev_run hsa) (ev_tok_no st _ _ _ _ _ _ hk1))⟩
  · rename_i hb
    have hk0 := kindAt_of_not_at toks s pos.val kw ht (fun h => hb (hb0.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit compound.Branch))›
    exact ⟨hg, Grow.refl _, trivial, ⟨hm, hms⟩, fun rest => ev_tok_no st _ _ _ _ _ _ hk0⟩

end seedbed_python.parser
