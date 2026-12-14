import Proofs.Parser.ExceptClauses
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem named_clause_agree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (R : Spec.Rule)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (start : Usize) (hstart : pos.val < start.val)
    (hstartlt : start.val < toks.val.length) (hfitE : SeedsFit .expression seeds start.val)
    (hfitB : ∀ e, start.val < e → SeedsFit .block seeds e)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (acc0 : List (Spec.PTree Spec.Value)) (ai : Nat)
    (hact : ∀ (ev : Spec.Node) (e j k : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action (specSrc src) (specToks toks) R p q
        (.alt ai (.seq (acc0 ++ [.val (.node ev), .tok e, .tok j, .tok k, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) (some (Spec.tokSpan (specToks toks) j)) bs
          (Spec.extra (specToks toks) p q)))
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.named_clause src s pos x start ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n
          [.ref .expression, .tok .KwAs, .tok .Name, .tok .Colon, .ref .block] acc0 start.val)
        f (fun nodes tr hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt ai tr) hit)
        s r s' ⦄ := by
  unfold compound.named_clause
  step with hE seeds s start he hfitE hg hstartlt hml hm hms as ⟨r1, s1, hh⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hh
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_ref_error st _ _ .expression _ _ _ (ev_run g6)
      | TooDeep o =>
        exact ev_ref_none st _ _ .expression _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf g6))
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ev_ref_fail st _ _ .expression _ _ _ (ev_run g6)⟩
    | some kind =>
      simp only []
      obtain ⟨cv, hsa, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      have hev := ev_run hsa
      have ht1 := g1.1
      step with at_kind_spec s1 kind.«end» .KwAs
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b0, hb0⟩
      split
      · rename_i hb
        obtain ⟨hlt0, hkk0⟩ := hb0.mp hb
        have hk0 := kindAt_of_at toks s1 kind.«end».val .KwAs ht1 hlt0 hkk0
        have hnext0 := next_lt_at he ht1 hlt0 hkk0 (by simp)
        step as ⟨i, hi⟩
        step with at_kind_spec s1 i .Name
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hb'
          obtain ⟨hlt1, hkk1⟩ := hb1.mp hb'
          have hk1 := kindAt_of_at toks s1 i.val .Name ht1 hlt1 hkk1
          have hnext1 := next_lt_at he ht1 hlt1 hkk1 (by simp)
          step as ⟨i1, hi1⟩
          step with at_kind_spec s1 i1 .Colon
            (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
          split
          · rename_i hb''
            obtain ⟨hlt2, hkk2⟩ := hb2.mp hb''
            have hk2 := kindAt_of_at toks s1 i1.val .Colon ht1 hlt2 hkk2
            have hnext2 := next_lt_at he ht1 hlt2 hkk2 (by simp)
            step with node_range_exact s1 i i1 hlt1 (by scalar_tac) as ⟨nm, hnm⟩
            step as ⟨i2, hi2⟩
            have hiv : i.val = kind.«end».val + 1 := hi
            have hi1v : i1.val = kind.«end».val + 2 := hi1
            have hi2v : i2.val = kind.«end».val + 3 := hi2
            have hnmv : (some nm).map specSpan = some (Spec.tokSpan (specToks toks) i.val) := by
              subst hnm
              subst ht1
              simp [specSpan, Spec.tokSpan, specToks, specTok, hlt1]
            step with handler_body_agree st toks src seeds hr he R pos x f hf (some kind.value) (some nm) i2
              (hfitB _ (by scalar_tac)) (by rw [hi2v]; scalar_tac) (by scalar_tac)
              (some cv) (some (Spec.tokSpan (specToks toks) i.val)) hnmv hB
              (acc0 ++ [.val (.node cv), .tok kind.«end».val, .tok i.val, .tok i1.val]) ai
              (fun bs p e => by simpa using hact cv kind.«end».val i.val i1.val bs p e)
              s1 g1 (by rw [g2.1]; exact hml) g5 g7 (MeansOpt.some hmv) as ⟨r2, s2, h2⟩
            refine AltPostS.lift g2 h2 (fun hA => ?_)
            rw [hi2v] at hA
            refine lift_ref st _ _ .expression _ acc0 start.val kind.«end».val _ f hev ?_
            refine lift_tok st _ _ .KwAs _ _ kind.«end».val f hk0 ?_
            refine lift_tok st _ _ .Name _ _ (kind.«end».val + 1) f (by rw [← hiv]; exact hk1) ?_
            refine lift_tok st _ _ .Colon _ _ (kind.«end».val + 1 + 1) f
              (by rw [show kind.«end».val + 1 + 1 = i1.val by scalar_tac]; exact hk2) ?_
            simpa [hiv, hi1v] using hA
          · rename_i hb''
            have hk2 := kindAt_of_not_at toks s1 i1.val .Colon ht1 (fun h => hb'' (hb2.mpr h))
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            have hiv : i.val = kind.«end».val + 1 := hi
            have hi1v : i1.val = kind.«end».val + 2 := hi1
            exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
              ev_ref_ok st _ _ .expression _ _ _ _ _ hev (ev_tok_yes st _ _ .KwAs _ _ _ hk0
                (ev_tok_yes st _ _ .Name _ _ _ (by rw [← hiv]; exact hk1)
                  (ev_tok_no st _ _ .Colon _ _ _ (by
                    rw [show kind.«end».val + 1 + 1 = i1.val by scalar_tac]; exact hk2))))⟩
        · rename_i hb'
          have hk1 := kindAt_of_not_at toks s1 i.val .Name ht1 (fun h => hb' (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          have hiv : i.val = kind.«end».val + 1 := hi
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
            ev_ref_ok st _ _ .expression _ _ _ _ _ hev (ev_tok_yes st _ _ .KwAs _ _ _ hk0
              (ev_tok_no st _ _ .Name _ _ _ (by rw [← hiv]; exact hk1)))⟩
      · rename_i hb
        have hk0 := kindAt_of_not_at toks s1 kind.«end».val .KwAs ht1 (fun h => hb (hb0.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          ev_ref_ok st _ _ .expression _ _ _ _ _ hev (ev_tok_no st _ _ .KwAs _ _ _ hk0)⟩

end seedbed_python.parser
