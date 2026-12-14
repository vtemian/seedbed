import Proofs.Parser.WithStmtFinish
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def FlavorFactsW (toks : alloc.vec.Vec token.Token) (pos : Nat) : Option compound.Flavor → Prop
  | none => Spec.kindAt (specToks toks) pos ≠ some .KwWith ∧
      (Spec.kindAt (specToks toks) pos ≠ some .KwAsync ∨ Spec.kindAt (specToks toks) (pos + 1) ≠ some .KwWith)
  | some .Plain => Spec.kindAt (specToks toks) pos = some .KwWith ∧ pos + 1 + 0 < toks.val.length
  | some .Async => Spec.kindAt (specToks toks) pos = some .KwAsync ∧
      Spec.kindAt (specToks toks) (pos + 1) = some .KwWith ∧ pos + 2 < toks.val.length

theorem flavor_at_with_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize) (he : EndsEof toks)
    (hg : Good toks s) :
    compound.flavor_at s pos .KwWith ⦃ o => FlavorFactsW toks pos.val o ⦄ := by
  have ht := hg.1
  unfold compound.flavor_at
  step with at_kind_spec s pos .KwWith (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hlt, hk⟩ := hb.mp hbt
    have hk' := kindAt_of_at toks s pos.val .KwWith ht hlt hk
    have hn := next_lt_at he ht hlt hk (by simp)
    step*
    exact ⟨hk', by scalar_tac⟩
  · rename_i hbt
    have hk0 := kindAt_of_not_at toks s pos.val .KwWith ht (fun h => hbt (hb.mpr h))
    step with at_kind_spec s pos .KwAsync (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt, hk⟩ := hb1.mp hb1t
      have hk1 := kindAt_of_at toks s pos.val .KwAsync ht hlt hk
      have hn := next_lt_at he ht hlt hk (by simp)
      step as ⟨i, hi⟩
      have hi' : i.val = pos.val + 1 := hi
      step with at_kind_spec s i .KwWith (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨b2, hb2⟩
      split
      · rename_i hb2t
        obtain ⟨hlt2, hk2⟩ := hb2.mp hb2t
        have hk3 := kindAt_of_at toks s i.val .KwWith ht hlt2 hk2
        rw [hi'] at hk3
        have hn2 := next_lt_at he ht hlt2 hk2 (by simp)
        rw [hi'] at hn2
        step*
        exact ⟨hk1, hk3, hn2⟩
      · rename_i hb2t
        have hk3 := kindAt_of_not_at toks s i.val .KwWith ht (fun h => hb2t (hb2.mpr h))
        rw [hi'] at hk3
        step*
        exact ⟨hk0, Or.inr hk3⟩
    · rename_i hb1t
      have hk1 := kindAt_of_not_at toks s pos.val .KwAsync ht (fun h => hb1t (hb1.mpr h))
      step*
      exact ⟨hk0, Or.inl hk1⟩


def withAfterM (fl : compound.Flavor) (source : Slice U8) (state : Parser) (pos val : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let i ← compound.after_keyword pos fl
  let (r1, state1) ← compound.with_clauses source state i val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => let r2 ← no_match tree.NodeId
              ok (r2, state1)
    | some clauses => finishWithM fl state1 pos clauses
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

def withBody : RuleFn := fun source state pos val => do
  let o ← compound.flavor_at state pos token.TokenKind.KwWith
  match o with
  | none => let r1 ← no_match tree.NodeId
            ok (r1, state)
  | some flavor => withAfterM flavor source state pos val

theorem parse_with_stmt_eq : compound.parse_with_stmt = viaDescend withBody := by
  funext src s pos x
  unfold compound.parse_with_stmt viaDescend withBody withAfterM finishWithM
  rfl

def withAlt0 : Spec.Peg Spec.Rule := .seq (.tok .KwWith :: parHead (parTailL .Plain))

def withAlt1 : Spec.Peg Spec.Rule := .seq (.tok .KwWith :: plHead plTailL)

def withAlt2 : Spec.Peg Spec.Rule := .seq (.tok .KwAsync :: .tok .KwWith :: parHead (parTailL .Async))

def withAlt3 : Spec.Peg Spec.Rule := .seq (.tok .KwAsync :: .tok .KwWith :: plHead plTailL)

theorem with_body (st : Spec.Stubs) : (Spec.grammar st).body .with_stmt =
    .choice ([withAlt0, withAlt1, withAlt2] ++ [withAlt3]) := rfl

theorem with_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .with_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)

theorem with_F_plain (hA : Spec.kindAt toks p = some .KwWith) :
    chainTo [cx st src toks p n withAlt0, cx st src toks p n withAlt1, cx st src toks p n withAlt2] 0
      (cx st src toks p n withAlt3) = Fw st src toks .Plain p (p + 1) n := by
  simp [chainTo, cx_seq, withAlt0, withAlt1, withAlt2, withAlt3, SQ_tok, hA, Fw, FaF, FbF, forPre,
    chooseNext, parIdx]

theorem with_F_async (hA : Spec.kindAt toks p = some .KwAsync) (hF : Spec.kindAt toks (p + 1) = some .KwWith) :
    chainTo [cx st src toks p n withAlt0, cx st src toks p n withAlt1, cx st src toks p n withAlt2] 0
      (cx st src toks p n withAlt3) = Fw st src toks .Async p (p + 1 + 1) n := by
  simp [chainTo, cx_seq, withAlt0, withAlt1, withAlt2, withAlt3, SQ_tok, hA, hF, Fw, FaF, FbF, forPre,
    chooseNext, parIdx]

theorem with_F_none (hA : Spec.kindAt toks p ≠ some .KwWith)
    (hB : Spec.kindAt toks p ≠ some .KwAsync ∨ Spec.kindAt toks (p + 1) ≠ some .KwWith) :
    chainTo [cx st src toks p n withAlt0, cx st src toks p n withAlt1, cx st src toks p n withAlt2] 0
      (cx st src toks p n withAlt3) = some .fail := by
  rcases hB with hB | hB <;>
  simp [chainTo, cx_seq, withAlt0, withAlt1, withAlt2, withAlt3, SQ_tok, hA, hB, chooseNext]

end

theorem with_after_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (fl : compound.Flavor) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .with_stmt seeds pos.val) (hd : pos.val + flavorLen fl < toks.val.length)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    ∀ s, Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      withAfterM fl src s pos x ⦃ r s' =>
        AltPostS st toks src seeds pos
          (Fw st (specSrc src) (specToks toks) fl pos.val (pos.val + flavorLen fl)) f
          (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .with_stmt pos.val nodes t hit)
          s r s' ⦄ := by
  intro s hg hml hm hms
  have hl1 : 1 ≤ flavorLen fl := by cases fl <;> simp [flavorLen]
  unfold withAfterM
  step with after_keyword_total toks fl pos hr hd.le as ⟨ip, hip⟩
  step with with_clauses_spec st toks src seeds hr he x f hf fl pos.val ip (by scalar_tac) hfit
    (by scalar_tac) hW hB s hg hml hm hms as ⟨r1, s1, h1, h2, h3, h4, h5⟩
  rw [hip] at h5
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨h1, h2, trivial, trivial, trivial, ?_⟩
      cases err with
      | InvalidSyntax o => exact h5
      | TooDeep o => exact h5
      | TooLarge => exact h5
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨h1, h2, trivial, trivial, h4, h5⟩
    | some clauses =>
      simp only []
      obtain ⟨hh1, hh2⟩ := h3
      obtain ⟨t, hev, is, bs, hmi, hmb, hact⟩ := h5
      have hlt := notEof_lt he hh2
      step with finish_with_spec toks hr s1 clauses fl pos is bs h1 hlt.le hmi hmb as ⟨r3, s2, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
      · exact ⟨f1, h2.trans f2, trivial, trivial, trivial, hbig⟩
      · refine ⟨f1, h2.trans f2, ⟨by scalar_tac, hlt.le, hid⟩, hh2,
          ⟨by rw [f3]; exact h4.1.grow f2.2, by rw [f3]; exact h4.2⟩, t, hev, _,
          hact pos.val clauses.«end».val, hmean⟩

end seedbed_python.parser
