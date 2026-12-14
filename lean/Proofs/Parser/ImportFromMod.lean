import Proofs.Parser.ImportFromTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem from_mod_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .import_from seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hr : Room toks)
    (hN : RuleSpec st toks src .dotted_name import.parse_dotted_name x)
    (hL : ListSpec st toks src .import_from_targets import.parse_import_from_targets x)
    (hT : TargetsSolid toks src st x) :
    AltSpec st toks src seeds pos fromModFn x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n fromModAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .import_from pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold fromModFn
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
      obtain ⟨items, hdc, hitems, hstar⟩ := star_dots3 (specToks toks) (pos.val + 1) (by rw [hlenS]; scalar_tac)
      rw [hlenS] at hdc hitems hstar
      have hcle := dotScan_le (specToks toks) (toks.val.length + 1) (pos.val + 1) 0 (by rw [hlenS]; scalar_tac)
      rw [hlenS] at hcle
      have hcnt' : cnt.val ≤ U32.max := by scalar_tac
      obtain ⟨h0, hl⟩ := he
      have hkE : Spec.kindAt (specToks toks) (toks.val.length - 1) = some .EndOfFile :=
        kindAt_of_at toks s (toks.val.length - 1) .EndOfFile ht (by rw [ht]; scalar_tac) (by subst ht; exact hl)
      have hadlt := dotScan_lt (specToks toks) (by rw [hlenS]; exact h0)
        (by rw [hlenS, hkE]; simp) (by rw [hlenS, hkE]; simp) (toks.val.length + 1) (pos.val + 1)
        (0) (by rw [hlenS]; exact hnext)
      rw [hlenS] at hadlt
      have hadge := dotScan_ge (specToks toks) (toks.val.length + 1) (pos.val + 1) 0
      have hadlt' : ad.val < toks.val.length := by scalar_tac
      have he : EndsEof toks := ⟨h0, hl⟩
      have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n fromModAlt) = fun n =>
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] ad.val .dotted_name).bind
            (kont st (specSrc src) (specToks toks) n [.tok .KwImport, .ref .import_from_targets]
              [.tok pos.val, .list items]) := by
        funext n
        show SQ st _ _ n _ [] pos.val = _
        rw [SQ_tok]
        simp only [hk', ↓reduceIte]
        rw [SQ_gen st _ _ n _ (by simp [Spec.Peg.isCut])]
        rw [hstar]
        simp only [Option.bind_some, kont, ← had]
        rw [SQ_ref]
        rfl
      rw [hF]
      step with hN seeds s ad he (SeedsFit.later hfit (by scalar_tac)) hg hadlt' hml hm hms as ⟨r1, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      have hAA := agree_of_agrees (agrees_fuel_le st _ _ .dotted_name _ _ hf _ g6) (Q := fun _ _ => True)
        (fun _ _ _ => trivial)
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err err =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
          cases err with
          | InvalidSyntax o => exact eventually_bind hAA (eventually_const (fun _ => rfl))
          | TooDeep o =>
            have h0 : Spec.run (Spec.grammar st) (specSrc src) (specToks s.tokens) f [] ad.val
              .dotted_name = none := hAA
            simp only [Agree, resErr, h0, Option.bind_none]
          | TooLarge => exact hAA
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only []
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
        | some module =>
          simp only []
          obtain ⟨v, hsa, hmv⟩ := g6
          obtain ⟨sp, rfl⟩ := dotted_name_specans_name st _ _ _ _ v hsa
          have hlt2 : ad.val < module.«end».val :=
            specAns_adv st _ _ .dotted_name ad.val module.«end».val _ (by decide)
              (by rw [specToks_length]; exact Nat.le_of_lt hadlt') hsa
          step with at_kind_spec s1 module.«end» .KwImport
            (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
          split
          · rename_i hb2
            obtain ⟨hlt3, hk3⟩ := hb1.mp hb2
            have hk3' := kindAt_of_at toks s1 module.«end».val .KwImport g1.1 hlt3 hk3
            have hnext3 := next_lt_at he g1.1 hlt3 hk3 (by simp)
            step as ⟨i1, hi1⟩
            have hi1' : i1.val = module.«end».val + 1 := hi1
            have hfit3 : SeedsFit .import_from_targets seeds i1.val := SeedsFit.later hfit (by scalar_tac)
            step with WP.spec_and
              (hL seeds s1 i1 he hfit3 g1 (by rw [hi1']; exact hnext3) (by rw [g2.1]; exact hml) g5 g7)
              (hT seeds s1 i1 he hfit3 g1 (by rw [hi1']; exact hnext3) (by rw [g2.1]; exact hml) g5 g7)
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
                subst_vars
                refine ⟨m1, g2.trans m2, trivial, trivial, trivial, ?_⟩
                cases err2 with
                | InvalidSyntax o =>
                  exact second_ev st _ _ .dotted_name .import_from_targets ad.val module.«end».val _ .KwImport
                    hk3' [] [.tok pos.val, .list items] .error hsa
                    (eventually_bind (ev_run m6) (eventually_const (fun n => by simp [kont, resOf])))
                | TooDeep o =>
                  exact second_deep st _ _ .dotted_name .import_from_targets ad.val module.«end».val _ .KwImport
                    hk3' [] [.tok pos.val, .list items] f hsa
                    (run_none_of_parseRule (parseRule_none_le st _ _ hf m6))
                | TooLarge => exact m6
            | Continue val2 =>
              simp only [unbranch] at hcf2
              subst hcf2
              cases val2 with
              | none =>
                simp only []
                step*
                obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
                exact ⟨m1, g2.trans m2, trivial, trivial, ⟨m5, m7⟩,
                  second_ev st _ _ .dotted_name .import_from_targets ad.val module.«end».val _ .KwImport
                    hk3' [] [.tok pos.val, .list items] .fail hsa
                    (lc_none st toks src .import_from_targets _ _ _ m6)⟩
              | some targets =>
                simp only []
                obtain ⟨vs, hsa2, hmv2⟩ := m6
                obtain ⟨h31, h32, h33, h34⟩ := m3
                obtain ⟨hs0, hs1, hs2⟩ := hsol
                unfold fromModTail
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
                    exact ⟨a1, g2.trans (m2.trans a2), trivial, trivial, trivial, hbig⟩
                | Continue val3 =>
                  simp only [unbranch] at hcf3
                  subst hcf3
                  simp only []
                  obtain ⟨e2, st2, ln2⟩ := a5 val3 rfl
                  have hmvg : Means (viewOf s3) module.value (.name .Load sp) :=
                    hmv.grow ((m2.trans a2).2)
                  step with node_text_range_name hr.1 s3 module.value sp .Load hmvg as ⟨tr, htr⟩
                  step with from_finish_spec toks (some tr) s3 val3 cnt pos targets.«end» a1 hr
                    (by scalar_tac) h32 hcnt' as ⟨r5, s5, f1, f2, f3, f4⟩
                  have hgrow : (viewOf s2).Sub (viewOf s3) := a2.2
                  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, lv, rfl, hlv, hid, hh1, hh2, hn⟩
                  · exact ⟨f1, g2.trans (m2.trans (a2.trans f2)), trivial, trivial, trivial, hlen⟩
                  · refine ⟨f1, g2.trans (m2.trans (a2.trans f2)),
                      ⟨by scalar_tac, h32, by rw [viewOf_nodes hn]; simp [hid]⟩,
                      ⟨hs0, hs1, hs2⟩, ⟨by rw [f3, a3]; exact MemoCorrect.grow m5 (a2.2.trans f2.2),
                        by rw [f3, a3]; exact m7⟩,
                      .seq [.tok pos.val, .list items, .val (.node (.name .Load sp)), .tok module.«end».val,
                        .val (.nodes vs)],
                      second_ev st _ _ .dotted_name .import_from_targets ad.val module.«end».val _ .KwImport
                        hk3' [] [.tok pos.val, .list items] _ hsa
                        (lc_yes st toks src .import_from_targets _ targets.«end».val vs [] _ _ hsa2
                          (fun n => by simp [SQ_nil])),
                      ⟨.importFrom (some sp) vs (Spec.dotCount items)
                        (Spec.extra (specToks toks) pos.val targets.«end».val),
                        import_from_act0 st _ _ _ _ _ _ _ _ _, ?_⟩⟩
                    rw [extra_range toks pos.val targets.«end».val hp hs1 hs0 hs2, hn]
                    obtain ⟨K, hK⟩ := hmv2.grow hgrow
                    have := import_from_means (viewOf s3) id val3
                      ⟨(toks.val[pos.val]).range.start, (toks.val[targets.«end».val - 1]).range.«end»⟩ (some tr) lv _ vs K
                      (by simpa [viewOf, treeView] using hid) (by
                        rw [e2]
                        simp only [st2, ln2, vec_deref_length]
                        have := slice_append (viewOf s2).lists targets.value.val
                        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this)
                      (hK K (Nat.le_refl _))
                    simp only [Option.map_some] at this
                    rw [hlv, hcnt, ← hdc, htr] at this
                    exact this
          · rename_i hb2
            have hk3n := kindAt_of_not_at toks s1 module.«end».val .KwImport g1.1 (fun h => hb2 (hb1.mpr h))
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
              eventually_bind (ev_run hsa) (eventually_const (fun n => by
                simp [kont, resOf, SQ_tok, hk3n]))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwFrom ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, fromModAlt, Spec.exec, Spec.execSeq, hk'])⟩

end seedbed_python.parser
