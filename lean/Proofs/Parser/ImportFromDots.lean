import Proofs.Parser.ImportFromTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem from_dots_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .import_from seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hr : Room toks)
    (hL : ListSpec st toks src .import_from_targets import.parse_import_from_targets x)
    (hT : TargetsSolid toks src st x) :
    AltSpec st toks src seeds pos fromDotsFn x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n fromDotsAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .import_from pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold fromDotsFn
  step with at_kind_spec s pos .KwFrom (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwFrom ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have h3 := hr.2.2
    have h4 := hr.1
    step with skip_dots_scan toks s i 0#usize hg (by scalar_tac) (by scalar_tac) as ⟨r, v, hr1, hv⟩
    subst hr1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => cases hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      obtain ⟨ad, cnt⟩ := v
      have hsc := hv (toks.val.length + 1) (by scalar_tac)
      rw [hi'] at hsc
      have had : ad.val = (dotScan (specToks toks) (toks.val.length + 1) (pos.val + 1) 0).1 :=
        congrArg Prod.fst hsc
      have hcnt : cnt.val = (dotScan (specToks toks) (toks.val.length + 1) (pos.val + 1) 0).2 :=
        congrArg Prod.snd hsc
      have hlenS : (specToks toks).length = toks.val.length := specToks_length toks
      obtain ⟨items, hdc, hitems, hplus⟩ := plus_dots3 (specToks toks) (pos.val + 1) (by rw [hlenS]; scalar_tac)
      rw [hlenS] at hdc hitems hplus
      have hcle := dotScan_le (specToks toks) (toks.val.length + 1) (pos.val + 1) 0 (by rw [hlenS]; scalar_tac)
      rw [hlenS] at hcle
      have hcnt' : cnt.val ≤ U32.max := by scalar_tac
      rw [← had] at hitems hplus
      rw [← hcnt] at hdc
      change WP.spec (if ad = i then _ else _) _
      split
      · rename_i hq
        have hq' : ad.val = pos.val + 1 := by rw [hq]; exact hi'
        have hit0 : items = [] := by
          rcases hitems with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd h (by rw [hq']; exact Nat.lt_irrefl _)
        subst hit0
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        refine ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => ?_)⟩
        show SQ st _ _ n _ [] pos.val = _
        rw [SQ_tok]
        simp only [hk', ↓reduceIte]
        rw [SQ_gen st _ _ n _ (by simp [Spec.Peg.isCut])]
        rw [hplus]
        simp only [Option.bind_some, Spec.plusRes, kont]
      · rename_i hq
        have hit1 : items ≠ [] := by
          rcases hitems with ⟨-, h⟩ | ⟨h, -⟩
          · exact absurd (UScalar.eq_of_val_eq (by rw [hi']; exact h)) hq
          · exact h
        have hlt1 : pos.val + 1 < ad.val := by
          rcases hitems with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h hit1
          · exact h
        have hpr : Spec.plusRes (Spec.Res.ok (Spec.PTree.list items) ad.val) =
            Spec.Res.ok (Spec.PTree.list items) ad.val := by
          cases items with
          | nil => exact absurd rfl hit1
          | cons a l => rfl
        have hadlt : ad.val < toks.val.length := by
          obtain ⟨h0, hl⟩ := he
          have hkE : Spec.kindAt (specToks toks) (toks.val.length - 1) = some .EndOfFile :=
            kindAt_of_at toks s (toks.val.length - 1) .EndOfFile ht (by rw [ht]; scalar_tac) (by subst ht; exact hl)
          have := dotScan_lt (specToks toks) (by rw [hlenS]; exact h0)
            (by rw [hlenS, hkE]; simp) (by rw [hlenS, hkE]; simp) (toks.val.length + 1) (pos.val + 1)
            (0) (by rw [hlenS]; exact hnext)
          rw [hlenS, ← had] at this
          exact this
        step with at_kind_spec s ad .KwImport
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hb2
          obtain ⟨hlt3, hk3⟩ := hb1.mp hb2
          have hk3' := kindAt_of_at toks s ad.val .KwImport ht hlt3 hk3
          have hnext3 := next_lt_at he ht hlt3 hk3 (by simp)
          have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n fromDotsAlt) = fun n =>
              (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (ad.val + 1)
                .import_from_targets).bind
                (kont st (specSrc src) (specToks toks) n [] [.tok pos.val, .list items, .tok ad.val]) := by
            funext n
            show SQ st _ _ n _ [] pos.val = _
            rw [SQ_tok]
            simp only [hk', ↓reduceIte]
            rw [SQ_gen st _ _ n _ (by simp [Spec.Peg.isCut])]
            rw [hplus, hpr]
            simp only [Option.bind_some, kont]
            rw [SQ_tok]
            simp only [hk3', ↓reduceIte]
            rw [SQ_ref]
            rfl
          rw [hF]
          step as ⟨i1, hi1⟩
          have hi1' : i1.val = ad.val + 1 := hi1
          have hfit3 : SeedsFit .import_from_targets seeds i1.val := SeedsFit.later hfit (by scalar_tac)
          step with WP.spec_and
            (hL seeds s i1 he hfit3 hg (by rw [hi1']; exact hnext3) hml hm hms)
            (hT seeds s i1 he hfit3 hg (by rw [hi1']; exact hnext3) hml hm hms)
            as ⟨r2, s2, m, hsol⟩
          obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := m
          rw [hi1'] at m6
          step as ⟨cf2, hcf2⟩
          cases cf2 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err err2 =>
              simp only [unbranch] at hcf2
              subst hcf2
              step*
              obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
              exact ⟨m1, m2, trivial, trivial, trivial,
                lc_err st toks src _ _ _ _ hf _ _ _ _ m6⟩
          | Continue val2 =>
            simp only [unbranch] at hcf2
            subst hcf2
            cases val2 with
            | none =>
              simp only []
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
              exact ⟨m1, m2, trivial, trivial, ⟨m5, m7⟩, lc_none st toks src _ _ _ _ m6⟩
            | some targets =>
              simp only []
              obtain ⟨vs, hsa2, hmv2⟩ := m6
              obtain ⟨h31, h32, h33, h34⟩ := m3
              obtain ⟨hs0, hs1, hs2⟩ := hsol
              unfold fromDotsTail
              step with add_list_content toks s2 (alloc.vec.Vec.deref targets.value) m1 hr
                as ⟨r3, s3, a1, a2, a3, a4, a5⟩
              step as ⟨cf3, hcf3⟩
              cases cf3 with
              | Break residual =>
                cases residual with
                | Ok y => exact nomatch y
                | Err e3 =>
                  simp only [unbranch] at hcf3
                  subst hcf3
                  step*
                  obtain ⟨he3, hbig⟩ := a4 e3 rfl
                  subst he3
                  obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
                  exact ⟨a1, m2.trans a2, trivial, trivial, trivial, hbig⟩
              | Continue val3 =>
                simp only [unbranch] at hcf3
                subst hcf3
                simp only []
                obtain ⟨e2, st2, ln2⟩ := a5 val3 rfl
                step with from_finish_spec toks none s3 val3 cnt pos targets.«end» a1 hr
                  (by scalar_tac) h32 hcnt' as ⟨r5, s5, f1, f2, f3, f4⟩
                have hgrow : (viewOf s2).Sub (viewOf s3) := a2.2
                rcases f4 with ⟨rfl, hlen⟩ | ⟨id, lv, rfl, hlv, hid, hh1, hh2, hn⟩
                · exact ⟨f1, m2.trans (a2.trans f2), trivial, trivial, trivial, hlen⟩
                · refine ⟨f1, m2.trans (a2.trans f2),
                    ⟨by scalar_tac, h32, by rw [viewOf_nodes hn]; simp [hid]⟩,
                    ⟨hs0, hs1, hs2⟩, ⟨by rw [f3, a3]; exact MemoCorrect.grow m5 (a2.2.trans f2.2),
                      by rw [f3, a3]; exact m7⟩,
                    .seq [.tok pos.val, .list items, .tok ad.val, .val (.nodes vs)],
                    lc_yes st toks src .import_from_targets _ targets.«end».val vs [] _ _ hsa2
                      (fun n => by simp [SQ_nil]),
                    ⟨.importFrom none vs (Spec.dotCount items)
                      (Spec.extra (specToks toks) pos.val targets.«end».val),
                      import_from_act1 st _ _ _ _ _ _ _, ?_⟩⟩
                  rw [extra_range toks pos.val targets.«end».val hp hs1 hs0 hs2, hn]
                  obtain ⟨K, hK⟩ := hmv2.grow hgrow
                  have := import_from_means (viewOf s3) id val3
                    ⟨(toks.val[pos.val]).range.start, (toks.val[targets.«end».val - 1]).range.«end»⟩
                    none lv _ vs K
                    (by simpa [viewOf, treeView] using hid) (by
                      rw [e2]
                      simp only [st2, ln2, vec_deref_length]
                      have := slice_append (viewOf s2).lists targets.value.val
                      simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this)
                    (hK K (Nat.le_refl _))
                  simp only [Option.map_none] at this
                  rw [hlv, ← hdc] at this
                  exact this
        · rename_i hb2
          have hk3n := kindAt_of_not_at toks s ad.val .KwImport ht (fun h => hb2 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          refine ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => ?_)⟩
          show SQ st _ _ n _ [] pos.val = _
          rw [SQ_tok]
          simp only [hk', ↓reduceIte]
          rw [SQ_gen st _ _ n _ (by simp [Spec.Peg.isCut])]
          rw [hplus, hpr]
          simp only [Option.bind_some, kont]
          rw [SQ_tok]
          simp [hk3n]
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwFrom ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, fromDotsAlt, Spec.exec, Spec.execSeq, hk'])⟩

end seedbed_python.parser
