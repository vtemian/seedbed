import Proofs.Parser.ForStmtHeader
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def HeaderAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (i : Nat)
    (pre : List (Spec.PTree Spec.Value)) (p0 f : Nat) (s' : Parser) :
    core.result.Result (Option (Hit (tree.NodeId × tree.NodeId))) error.ParseError → Prop
  | .Ok none => Eventually (fun n => SQx st (specSrc src) (specToks toks) i n (.ref .star_targets :: forTail) pre p0) .fail
  | .Ok (some hit) => ∃ tv iv e1 e2, SpecAns st (specSrc src) (specToks toks) .star_targets p0 (.matched (.node tv) e1) ∧
      Spec.kindAt (specToks toks) e1 = some .KwIn ∧
      SpecAns st (specSrc src) (specToks toks) .star_expressions (e1 + 1) (.matched (.node iv) e2) ∧
      Spec.kindAt (specToks toks) e2 = some .Colon ∧ hit.«end».val = e2 + 1 ∧
      e2 + 1 < toks.val.length ∧ Means (viewOf s') hit.value.1 tv ∧ Means (viewOf s') hit.value.2 iv
  | .Err (.InvalidSyntax _) =>
      Eventually (fun n => SQx st (specSrc src) (specToks toks) i n (.ref .star_targets :: forTail) pre p0) .error
  | .Err (.TooDeep _) =>
      SQx st (specSrc src) (specToks toks) i f (.ref .star_targets :: forTail) pre p0 = none
  | .Err .TooLarge => (viewOf s').Big

theorem for_header_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (i : Nat) (pre : List (Spec.PTree Spec.Value)) (pos0 : Nat) (p0 x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .for_stmt seeds pos0) (hlt0 : pos0 < p0.val) (hp0 : p0.val < toks.val.length)
    (he : EndsEof toks)
    (hS : RuleSpec st toks src .star_targets target.parse_star_targets x)
    (hX : RuleSpec st toks src .star_expressions expression.parse_star_expressions x)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.for_header src s p0 x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks p0 r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧
      HeaderAgree st toks src i pre p0.val f s' r ⦄ := by
  have hF1 : (fun n => SQx st (specSrc src) (specToks toks) i n (.ref .star_targets :: forTail) pre p0.val) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p0.val .star_targets).bind
        (kx st (specSrc src) (specToks toks) i n forTail pre) := by
    funext n
    rw [SQx_ref]
  unfold compound.for_header
  step with hS seeds s p0 he (SeedsFit.later hfit hlt0) hg hp0 hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, ?_⟩
      have hKe : ∀ n, kx st (specSrc src) (specToks toks) i n forTail pre .error = some .error := fun n => rfl
      have hh := cc_err st toks src .star_targets p0.val f (x.val / 2) hf (viewOf s1)
        (fun n => kx st (specSrc src) (specToks toks) i n forTail pre) hKe (Q := fun _ _ => True) err g6
      cases err with
      | InvalidSyntax o => simp only [HeaderAgree]; rw [hF1]; exact hh
      | TooDeep o => simp only [HeaderAgree]; rw [SQx_ref]; exact hh
      | TooLarge => exact hh
  | Continue val1 =>
    simp only [unbranch] at hcf
    subst hcf
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.NodeId × tree.NodeId)))›
      refine ⟨g1, g2, trivial, ⟨g5, g7⟩, ?_⟩
      simp only [HeaderAgree]
      rw [hF1]
      exact cc_none st _ _ _ _ _ (fun n => rfl) g6
    | some tgt =>
      simp only []
      obtain ⟨tv, hsa, hmt⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      step with at_kind_spec s1 tgt.«end» .KwIn (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨b1, hb1⟩
      split
      · rename_i hbb
        obtain ⟨hlt, hk⟩ := hb1.mp hbb
        have hk' := kindAt_of_at toks s1 tgt.«end».val .KwIn g1.1 hlt hk
        have hnext := next_lt_at he g1.1 hlt hk (by simp)
        step as ⟨i1, hi1⟩
        have hi1' : i1.val = tgt.«end».val + 1 := hi1
        step with hX seeds s1 i1 he (SeedsFit.later hfit (by scalar_tac)) g1 (by rw [hi1']; exact hnext)
          (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, hh⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hh
        rw [hi1'] at c6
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
            refine ⟨c1, g2.trans c2, trivial, trivial, ?_⟩
            have hKe : ∀ n, kx st (specSrc src) (specToks toks) i n forTail2
                (pre ++ [.val (.node tv), .tok tgt.«end».val, .empty]) .error = some .error := fun n => rfl
            have hh := cc_err st toks src .star_expressions (tgt.«end».val + 1) f (x.val / 2) hf (viewOf s2)
              (fun n => kx st (specSrc src) (specToks toks) i n forTail2
                (pre ++ [.val (.node tv), .tok tgt.«end».val, .empty])) hKe (Q := fun _ _ => True) err c6
            have hw := hdr_wrap1 st (specSrc src) (specToks toks) i pre p0.val tgt.«end».val f tv
              (Q := fun _ _ => True) (L := (viewOf s2).Big) hsa hk' (r := .Err err) hh
            cases err with
            | InvalidSyntax o => simp only [HeaderAgree]; rw [hF1]; exact hw
            | TooDeep o => simp only [HeaderAgree]; rw [SQx_ref]; exact hw
            | TooLarge => exact hw
        | Continue val2 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.NodeId × tree.NodeId)))›
            refine ⟨c1, g2.trans c2, trivial, ⟨c5, c7⟩, ?_⟩
            simp only [HeaderAgree]
            rw [hF1]
            exact hdr_wrap1 st _ _ i pre p0.val tgt.«end».val f tv (Q := fun _ _ => True) (L := True)
              (r := .Ok none) hsa hk' (cc_none st _ _ _ _ _ (fun n => rfl) c6)
          | some iter =>
            simp only []
            obtain ⟨iv, hsb, hmi⟩ := c6
            obtain ⟨d1, d2, d3⟩ := c3
            step with at_kind_spec s2 iter.«end» .Colon
              (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
            split
            · rename_i hbc
              obtain ⟨hlt2, hk2⟩ := hb2.mp hbc
              have hkc := kindAt_of_at toks s2 iter.«end».val .Colon c1.1 hlt2 hk2
              have hnext2 := next_lt_at he c1.1 hlt2 hk2 (by simp)
              step as ⟨i2, hi2⟩
              have hi2' : i2.val = iter.«end».val + 1 := hi2
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (some _)›
              refine ⟨c1, g2.trans c2, ⟨by scalar_tac, by scalar_tac⟩, ⟨c5, c7⟩,
                tv, iv, tgt.«end».val, iter.«end».val, hsa, hk', hsb, hkc, by simpa using hi2', hnext2,
                hmt.grow (c2.2), hmi⟩
            · rename_i hbc
              have hkc := kindAt_of_not_at toks s2 iter.«end».val .Colon c1.1 (fun h => hbc (hb2.mpr h))
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.NodeId × tree.NodeId)))›
              refine ⟨c1, g2.trans c2, trivial, ⟨c5, c7⟩, ?_⟩
              simp only [HeaderAgree]
              rw [hF1]
              exact hdr_wrap1 st _ _ i pre p0.val tgt.«end».val f tv (Q := fun _ _ => True) (L := True)
                (r := .Ok none) hsa hk' (hdr_wrap2_no st _ _ i _ _ _ iv hsb hkc)
      · rename_i hbb
        have hk' := kindAt_of_not_at toks s1 tgt.«end».val .KwIn g1.1 (fun h => hbb (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (tree.NodeId × tree.NodeId)))›
        refine ⟨g1, g2, trivial, ⟨g5, g7⟩, ?_⟩
        simp only [HeaderAgree]
        rw [hF1]
        exact hdr_wrap1_no st _ _ i pre _ _ tv hsa hk'

end seedbed_python.parser
