import Proofs.Parser.KeywordPattern
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kwp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .keyword_pattern seeds pos.val)
    (hr : Room toks) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hP : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    AltSpecG st toks src seeds pos kwpBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n kwpAlt) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .keyword_pattern pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold kwpBody
  step with at_kind_spec s pos .Name kind_name as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Name ht hlt hk
    have hnext := next_lt_at he ht hlt hk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with at_kind_spec s i .Equal
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
      have hk2' := kindAt_of_at toks s i.val .Equal ht hlt2 hk2
      rw [hi'] at hk2'
      have hnext2 := next_lt_at he ht hlt2 hk2 (by simp)
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = pos.val + 2 := hi1
      have hF := kwp_chain st (specToks toks) (specSrc src) pos.val hk' hk2'
      step with hP seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
        (by rw [hi1']; scalar_tac) hml hm hms as ⟨r1, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      rw [hi1'] at g6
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
          refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
          rw [hF]
          exact ke_err st toks src _ _ _ _ hf _ _ _ _ g6
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only []
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
          refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ?_⟩
          rw [hF]
          exact lc_none st toks src _ _ _ _ g6
        | some value =>
          simp only []
          obtain ⟨v, hsa, hmv⟩ := g6
          obtain ⟨d1, d2, d3⟩ := g3
          have hpos1 : pos.val < s1.tokens.val.length := by rw [g1.1]; exact hp
          step with add_name_exact toks s1 .Load pos g1 hr hpos1 as ⟨r2, s2, k1, k2, k3, k4⟩
          have hm2 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val := by
            rw [k3]; exact MemoCorrect.grow g5 k2.2
          have hms2 : MemoSolid toks s2.memo.val := by rw [k3]; exact g7
          rcases k4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hv⟩
          · step as ⟨cf2, hcf2⟩
            simp only [unbranch] at hcf2
            cases cf2 with
            | Continue y => cases hcf2
            | Break residual =>
              cases residual with
              | Ok y => exact nomatch y
              | Err e =>
                cases hcf2
                step*
                obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
                exact ⟨k1, g2.trans k2, trivial, trivial, trivial, hbig⟩
          · step as ⟨cf2, hcf2⟩
            simp only [unbranch] at hcf2
            cases cf2 with
            | Break residual =>
              cases residual with
              | Ok y => exact nomatch y
              | Err e => cases hcf2
            | Continue val2 =>
              simp only [core.result.Result.Ok.injEq] at hcf2
              subst hcf2
              simp only []
              step as ⟨r3, hr3⟩
              subst hr3
              have hl2 : s2.arena.nodes.val.length = s1.arena.nodes.val.length + 1 := by
                rw [viewOf_nodes hv]; simp
              have hrng : (s1.tokens.val[pos.val]'hpos1).range = (toks.val[pos.val]).range := by
                simp only [g1.1]
              have hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n kwpAlt)
                  (.ok (.seq [.tok pos.val, .tok (pos.val + 1), .val (.node v)]) value.«end».val) := by
                rw [hF]
                exact eventually_bind (ev_run hsa) (eventually_const (fun n => by simp [kont, resOf, SQ_nil]))
              refine ⟨k1, g2.trans k2, ⟨by scalar_tac, d2, ?_, by scalar_tac⟩, g4, ⟨hm2, hms2⟩,
                .seq [.tok pos.val, .tok (pos.val + 1), .val (.node v)], hev,
                .pair (some (.name .Load (Spec.tokSpan (specToks toks) pos.val))) v,
                kwpActionHolds st _ _ _ _ _ _,
                some (.name .Load (Spec.tokSpan (specToks toks) pos.val)), v, rfl, ?_, hmv.grow k2.2⟩
              · intro k hk
                have hk' : id = k := by simpa using hk
                subst hk'
                scalar_tac
              · show Means (viewOf s2) id _
                rw [hv, tokSpan_spec toks pos.val hp, ← hrng]
                exact name_means (viewOf s1) id _ .Load (by rw [hid]; rfl)
    · rename_i hb2
      have hk2' := kindAt_of_not_at toks s i.val .Equal ht (fun h => hb2 (hbb2.mpr h))
      rw [hi'] at hk2'
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp [cx, kwpAlt, Spec.exec, Spec.execSeq, hk', hk2', Spec.Peg.isCut])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Name ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, kwpAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem kwp_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hr : Room toks) (hP : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    RawSpecG st toks src .keyword_pattern kwpBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG st toks src seeds .keyword_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specG st toks src seeds pos x _ _ _ 0 _
      (kwp_alt st toks src seeds pos x _ (by scalar_tac) hfit hr he hp hP))
  rw [chain_run st _ _ .keyword_pattern pos.val [] kwpAlt (kwp_not_leftRec st) (kwp_body st) n]
  rfl

theorem parse_keyword_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .pattern pattern.parse_pattern c) :
    SpecG st toks src .keyword_pattern pattern.parse_keyword_pattern b := by
  rw [parse_keyword_pattern_eq]
  exact desc_g_step st toks src .keyword_pattern kwpBody b
    (fun c hc => kwp_raw_step st toks src c hr (hP c hc))

end seedbed_python.parser
