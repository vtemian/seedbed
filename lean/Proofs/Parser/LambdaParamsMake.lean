import Proofs.Parser.LambdaParamsContent
import Proofs.Parser.FstringBuild
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem vec_deref_val' {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

def MakePost (toks : alloc.vec.Vec token.Token) (s : Parser) (start e : Usize)
    (h1 : start.val < toks.val.length) (h2 : e.val - 1 < toks.val.length) (mk : Spec.Span → Spec.Node)
    (r : core.result.Result tree.NodeId error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧ ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨
    ∃ id, r = .Ok id ∧ id.val < s'.arena.nodes.val.length ∧
      Means (viewOf s') id (mk (specSpan ⟨(toks.val[start.val]'h1).range.start,
        (toks.val[e.val - 1]'h2).range.«end»⟩)))

theorem MakePost.lift {toks : alloc.vec.Vec token.Token} {s s3 : Parser} {start e : Usize}
    {h1 : start.val < toks.val.length} {h2 : e.val - 1 < toks.val.length} {mk : Spec.Span → Spec.Node}
    {r : core.result.Result tree.NodeId error.ParseError} {s' : Parser}
    (h : MakePost toks s3 start e h1 h2 mk r s') (hg : Grow s s3) (hm : s3.memo = s.memo) :
    MakePost toks s start e h1 h2 mk r s' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨a1, hg.trans a2, by rw [a3, hm], a4⟩

theorem slashSz_eq (wd : Option SlashWithDefault) :
    slashOptSz wd = (slashPlainOf wd).length + (slashPairsOf wd).length := by
  cases wd <;> simp [slashOptSz, slashSz, slashPlainOf, slashPairsOf]

theorem starSz_eq (o : Option StarEtc) : starOptSz o = (starPairsOf o).length := by
  cases o <;> simp [starOptSz, starSz, starPairsOf]

def starSplit (star : Option StarEtc) :
    Result (Option tree.NodeId × alloc.vec.Vec tree.NodeId × alloc.vec.Vec (Option tree.NodeId) ×
      Option tree.NodeId) :=
  match star with
  | none => ok (none, alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new (Option tree.NodeId), none)
  | some star => do
    let v2 ← action.pair_names (alloc.vec.Vec.deref star.kwonlyargs)
    let v3 ← action.pair_optional_defaults (alloc.vec.Vec.deref star.kwonlyargs)
    ok (star.vararg, v2, v3, star.kwarg)

theorem star_split_content (star : Option StarEtc) :
    starSplit star ⦃ r => r.1 = starVarOf star ∧ r.2.1.val = (starPairsOf star).map (fun t => t.arg) ∧
      r.2.2.1.val = (starPairsOf star).map (fun t => t.value) ∧ r.2.2.2 = starKwOf star ⦄ := by
  unfold starSplit
  cases star with
  | none => simp [starVarOf, starPairsOf, starKwOf, alloc.vec.Vec.new]
  | some se =>
    simp only [starVarOf, starPairsOf, starKwOf]
    step with pair_names_content (alloc.vec.Vec.deref se.kwonlyargs) as ⟨v2, hv2⟩
    step with pair_optional_defaults_content (alloc.vec.Vec.deref se.kwonlyargs) as ⟨v3, hv3⟩
    simp_all [alloc.vec.Vec.deref]

def makeTail (s3 : Parser) (val val1 val2 : tree.NodeList) (vararg kwarg : Option tree.NodeId)
    (kwonly : alloc.vec.Vec tree.NodeId) (kwd : alloc.vec.Vec (Option tree.NodeId)) (start e : Usize) :
    Result (core.result.Result tree.NodeId error.ParseError × Parser) := do
  let (r3, state4) ← action.add_list s3 (alloc.vec.Vec.deref kwonly)
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    let (r4, state5) ← action.add_optional_list state4 (alloc.vec.Vec.deref kwd)
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue val4 =>
      action.add_node state5 (tree.NodeKind.Arguments
        { posonlyargs := val, args := val1, vararg := vararg, kwonlyargs := val3,
          kw_defaults := val4, kwarg := kwarg, defaults := val2 }) start e
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual tree.NodeId
          (core.convert.FromSame error.ParseError) residual
      ok (r5, state5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual tree.NodeId
        (core.convert.FromSame error.ParseError) residual
    ok (r4, state4)

theorem make_tail_means (toks : alloc.vec.Vec token.Token) (s3 : Parser) (val val1 val2 : tree.NodeList)
    (vararg kwarg : Option tree.NodeId) (kwonly : alloc.vec.Vec tree.NodeId)
    (kwd : alloc.vec.Vec (Option tree.NodeId)) (start e : Usize) (hg : Good toks s3) (hr : Room toks)
    (hlt : start.val < e.val) (he : e.val ≤ toks.val.length)
    (poI arI dfI : List tree.NodeId) (poN arN dfN koN : List Spec.Node) (kdN : List (Option Spec.Node))
    (vaN kwN : Option Spec.Node)
    (hpo : slice (viewOf s3).lists val.start.val val.len.val = some poI)
    (har : slice (viewOf s3).lists val1.start.val val1.len.val = some arI)
    (hdf : slice (viewOf s3).lists val2.start.val val2.len.val = some dfI)
    (mpo : MeansAll (viewOf s3) poI poN) (mar : MeansAll (viewOf s3) arI arN)
    (mdf : MeansAll (viewOf s3) dfI dfN) (mva : MeansO (viewOf s3) vararg vaN)
    (mkw : MeansO (viewOf s3) kwarg kwN) (mko : MeansAll (viewOf s3) (alloc.vec.Vec.deref kwonly).val koN)
    (mkd : MeansOAll (viewOf s3) (alloc.vec.Vec.deref kwd).val kdN) :
    makeTail s3 val val1 val2 vararg kwarg kwonly kwd start e ⦃ r s' =>
      MakePost toks s3 start e (by scalar_tac) (by scalar_tac)
        (fun sp => .arguments poN arN vaN koN kdN kwN dfN sp) r s' ⦄ := by
  unfold makeTail
  step with add_list_content toks s3 (alloc.vec.Vec.deref kwonly) hg hr as ⟨r4, s4, j1, j2, j3, j4, j5⟩
  step as ⟨cf3, hcf3⟩
  cases cf3 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf3
      subst hcf3
      step*
      obtain ⟨he', hbig⟩ := j4 e' rfl
      subst he'
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨j1, j2, j3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val3 =>
    simp only [unbranch] at hcf3
    subst hcf3
    simp only []
    obtain ⟨e4, st4, ln4⟩ := j5 val3 rfl
    step with add_optional_list_content toks s4 (alloc.vec.Vec.deref kwd) j1 hr as ⟨r5, s5, l1, l2, l3, l4, l5⟩
    step as ⟨cf4, hcf4⟩
    cases cf4 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch] at hcf4
        subst hcf4
        step*
        obtain ⟨he', hbig⟩ := l4 e' rfl
        subst he'
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨l1, j2.trans l2, by rw [l3, j3], Or.inl ⟨by simp [resErr], hbig⟩⟩
    | Continue val4 =>
      simp only [unbranch] at hcf4
      subst hcf4
      simp only []
      obtain ⟨e5, st5, ln5⟩ := l5 val4 rfl
      step with add_node_range_exact toks s5 (tree.NodeKind.Arguments
        { posonlyargs := val, args := val1, vararg := vararg, kwonlyargs := val3,
          kw_defaults := val4, kwarg := kwarg, defaults := val2 }) start e l1 hr hlt he
        as ⟨r6, s6, m1, m2, m3, m4⟩
      have hgrow : Grow s3 s5 := j2.trans l2
      refine ⟨m1, hgrow.trans m2, by rw [m3, l3, j3], ?_⟩
      rcases m4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
      · exact Or.inl ⟨rfl, hbig⟩
      · refine Or.inr ⟨id, rfl, ?_, ?_⟩
        · rw [viewOf_nodes hv]
          simp [hid]
        · rw [hv]
          have hsub : (viewOf s3).Sub (viewOf s5) := hgrow.2
          have hL : (viewOf s5).lists = (viewOf s3).lists ++ (alloc.vec.Vec.deref kwonly).val := by
            simp only [e5, e4]
          have hO : (viewOf s5).olists = (viewOf s4).olists ++ (alloc.vec.Vec.deref kwd).val := by
            simp only [e5]
          have hid' : id.val = (viewOf s5).nodes.length := by simpa [viewOf, treeView] using hid
          have hlists : ∀ (a : tree.NodeList) (l : List tree.NodeId),
              slice (viewOf s3).lists a.start.val a.len.val = some l →
              slice (viewOf s5).lists a.start.val a.len.val = some l :=
            fun a l h => slice_le hsub.2.1 _ _ l h
          have hko : slice (viewOf s5).lists val3.start.val val3.len.val = some (alloc.vec.Vec.deref kwonly).val := by
            rw [hL, st4, ln4]
            exact slice_append _ _
          have hkd : slice (viewOf s5).olists val4.start.val val4.len.val = some (alloc.vec.Vec.deref kwd).val := by
            rw [hO, st5, ln5]
            exact slice_append _ _
          exact arguments_means (viewOf s5) id val val1 val3 val2 val4 vararg kwarg _ poI arI
            (alloc.vec.Vec.deref kwonly).val dfI (alloc.vec.Vec.deref kwd).val poN arN koN dfN kdN vaN kwN hid'
            (hlists _ _ hpo) (hlists _ _ har) hko (hlists _ _ hdf) hkd (mpo.grow hsub) (mar.grow hsub)
            (mko.grow hsub) (mdf.grow hsub)
            (mkd.grow hsub) (mva.grow hsub) (mkw.grow hsub)

theorem make_arguments_means (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : action.ArgumentParts) (start e : Usize) (hg : Good toks s) (hr : Room toks)
    (hlt : start.val < e.val) (he : e.val ≤ toks.val.length) (hs : partsSz parts + start.val ≤ e.val)
    (wo plainS pl : List Spec.Node) (psS prs : List (Spec.Node × Option Spec.Node))
    (vaN : Option Spec.Node) (kwo : List (Spec.Node × Option Spec.Node)) (kwN : Option Spec.Node)
    (hw : MeansAll (viewOf s) parts.slash_without_default.val wo)
    (hsl : SlashMeans (viewOf s) parts.slash_with_default plainS psS)
    (hpl : MeansAll (viewOf s) parts.plain_names.val pl)
    (hpr : MeansPairs (viewOf s) parts.names_with_default.val prs)
    (hst : StarMeansV (viewOf s) parts.star_etc vaN kwo kwN) :
    action.make_arguments s parts start e ⦃ r s' =>
      MakePost toks s start e (by scalar_tac) (by scalar_tac)
        (fun sp => .arguments (wo ++ plainS ++ Spec.namesOf psS) (pl ++ Spec.namesOf prs) vaN
          (Spec.namesOf kwo) (kwo.map (fun p => p.2)) kwN (Spec.defaultsOf psS ++ Spec.defaultsOf prs) sp)
        r s' ⦄ := by
  have hRoom := hr
  unfold Room at hRoom
  have hsz : partsSz parts ≤ toks.val.length := by scalar_tac
  have hsz' := hsz
  unfold partsSz at hsz'
  have h1 := slashSz_eq parts.slash_with_default
  have h2 := List.length_filterMap_le (fun t : NameDefaultPair => t.value) parts.names_with_default.val
  have h3 := List.length_filterMap_le (fun t : NameDefaultPair => t.value)
    (slashPairsOf parts.slash_with_default)
  have h4 := starSz_eq parts.star_etc
  unfold action.make_arguments
  step with split_slash_content parts.slash_without_default parts.slash_with_default
    (by simp only [partsSz] at hs; scalar_tac) as ⟨posonly, sd, hpo, hsd⟩
  step with add_list_content toks s (alloc.vec.Vec.deref posonly) hg hr as ⟨r1, s1, g1, g2, g3, g4, g5⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain ⟨he', hbig⟩ := g4 e' rfl
      subst he'
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    simp only []
    obtain ⟨e1, st1, ln1⟩ := g5 val rfl
    step with pair_names_content (alloc.vec.Vec.deref parts.names_with_default) as ⟨v, hv⟩
    step with seq_extend_content parts.plain_names (alloc.vec.Vec.deref v)
      (by simp [alloc.vec.Vec.deref, hv]; simp only [partsSz] at hs; scalar_tac) as ⟨positional, hpos⟩
    step with add_list_content toks s1 (alloc.vec.Vec.deref positional) g1 hr as ⟨r2, s2, h1, h2, h3, h4, h5⟩
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain ⟨he', hbig⟩ := h4 e' rfl
        subst he'
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨h1, g2.trans h2, by rw [h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      simp only []
      obtain ⟨e2, st2, ln2⟩ := h5 val1 rfl
      step with pair_defaults_content (alloc.vec.Vec.deref parts.names_with_default) as ⟨v1, hv1⟩
      step with seq_extend_content sd (alloc.vec.Vec.deref v1)
        (by simp [alloc.vec.Vec.deref, hv1, hsd]; simp only [partsSz] at hs; scalar_tac) as ⟨defaults, hdef⟩
      step with add_list_content toks s2 (alloc.vec.Vec.deref defaults) h1 hr as ⟨r3, s3, i1, i2, i3, i4, i5⟩
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e' =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain ⟨he', hbig⟩ := i4 e' rfl
          subst he'
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          exact ⟨i1, (g2.trans h2).trans i2, by rw [i3, h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        simp only []
        obtain ⟨e3, st3, ln3⟩ := i5 val2 rfl
        have hgrow3 : Grow s s3 := (g2.trans h2).trans i2
        have hsub3 : (viewOf s).Sub (viewOf s3) := hgrow3.2
        have hmem3 : s3.memo = s.memo := by rw [i3, h3, g3]
        have hL1 : (viewOf s1).lists = (viewOf s).lists ++ (alloc.vec.Vec.deref posonly).val := by
          simp only [e1]
        have hL2 : (viewOf s2).lists = (viewOf s1).lists ++ (alloc.vec.Vec.deref positional).val := by
          simp only [e2]
        have hL3 : (viewOf s3).lists = (viewOf s2).lists ++ (alloc.vec.Vec.deref defaults).val := by
          simp only [e3]
        have hpo3 : slice (viewOf s3).lists val.start.val val.len.val = some (alloc.vec.Vec.deref posonly).val := by
          rw [hL3, hL2, hL1, st1, ln1]
          simp [slice, List.append_assoc, vec_deref_val']
        have har3 : slice (viewOf s3).lists val1.start.val val1.len.val = some (alloc.vec.Vec.deref positional).val := by
          rw [hL3, hL2, st2, ln2, hL1]
          simp [slice, List.append_assoc, vec_deref_val']
        have hdf3 : slice (viewOf s3).lists val2.start.val val2.len.val = some (alloc.vec.Vec.deref defaults).val := by
          rw [hL3, st3, ln3, hL2, hL1]
          simp [slice, List.append_assoc, vec_deref_val']
        have mpo : MeansAll (viewOf s3) (alloc.vec.Vec.deref posonly).val
            (wo ++ plainS ++ Spec.namesOf psS) := by
          have : (alloc.vec.Vec.deref posonly).val = posonly.val := vec_deref_val' _
          rw [this, hpo]
          exact ((hw.append hsl.1).append hsl.2.names).grow hsub3
        have mar : MeansAll (viewOf s3) (alloc.vec.Vec.deref positional).val (pl ++ Spec.namesOf prs) := by
          have : (alloc.vec.Vec.deref positional).val = positional.val := vec_deref_val' _
          rw [this, hpos]
          have hvv : (alloc.vec.Vec.deref v).val = v.val := vec_deref_val' _
          rw [hvv, hv]
          simpa only [vec_deref_val'] using (hpl.append hpr.names).grow hsub3
        have mdf : MeansAll (viewOf s3) (alloc.vec.Vec.deref defaults).val
            (Spec.defaultsOf psS ++ Spec.defaultsOf prs) := by
          have : (alloc.vec.Vec.deref defaults).val = defaults.val := vec_deref_val' _
          rw [this, hdef]
          have hvv : (alloc.vec.Vec.deref v1).val = v1.val := vec_deref_val' _
          rw [hvv, hv1, hsd]
          simpa only [vec_deref_val'] using (hsl.2.defaults.append hpr.defaults).grow hsub3
        have key : ∀ (vararg kwarg : Option tree.NodeId) (kwonly : alloc.vec.Vec tree.NodeId)
            (kwd : alloc.vec.Vec (Option tree.NodeId)), vararg = starVarOf parts.star_etc →
            kwarg = starKwOf parts.star_etc →
            kwonly.val = (starPairsOf parts.star_etc).map (fun t => t.arg) →
            kwd.val = (starPairsOf parts.star_etc).map (fun t => t.value) →
            makeTail s3 val val1 val2 vararg kwarg kwonly kwd start e ⦃ r s' =>
              MakePost toks s start e (by scalar_tac) (by scalar_tac)
                (fun sp => .arguments (wo ++ plainS ++ Spec.namesOf psS) (pl ++ Spec.namesOf prs) vaN
                  (Spec.namesOf kwo) (kwo.map (fun p => p.2)) kwN
                  (Spec.defaultsOf psS ++ Spec.defaultsOf prs) sp) r s' ⦄ := by
          intro vararg kwarg kwonly kwd hva hkwa hko hkd
          subst hva hkwa
          refine WP.spec_mono (make_tail_means toks s3 val val1 val2 _ _ kwonly kwd start e i1 hr hlt he
            _ _ _ _ _ _ (Spec.namesOf kwo) (kwo.map (fun p => p.2)) _ _ hpo3 har3 hdf3 mpo mar mdf (hst.1.grow hsub3) (hst.2.2.grow hsub3) ?_ ?_) ?_
          · have : (alloc.vec.Vec.deref kwonly).val = kwonly.val := vec_deref_val' _
            rw [this, hko]
            exact hst.2.1.names.grow hsub3
          · have : (alloc.vec.Vec.deref kwd).val = kwd.val := vec_deref_val' _
            rw [this, hkd]
            exact hst.2.1.values.grow hsub3
          · rintro ⟨r, s'⟩ h
            exact h.lift hgrow3 hmem3
        rcases hstar : parts.star_etc with _ | se
        · simp only [bind_ok]
          exact key none none (alloc.vec.Vec.new tree.NodeId) (alloc.vec.Vec.new (Option tree.NodeId))
            (by simp [starVarOf, hstar]) (by simp [starKwOf, hstar])
            (by simp [starPairsOf, hstar, alloc.vec.Vec.new]) (by simp [starPairsOf, hstar, alloc.vec.Vec.new])
        · simp only []
          step with pair_names_content (alloc.vec.Vec.deref se.kwonlyargs) as ⟨v2, hv2⟩
          step with pair_optional_defaults_content (alloc.vec.Vec.deref se.kwonlyargs) as ⟨v3, hv3⟩
          exact key _ _ v2 v3 (by simp [starVarOf, hstar]) (by simp [starKwOf, hstar])
            (by simp [starPairsOf, hstar, hv2, alloc.vec.Vec.deref]) (by simp [starPairsOf, hstar, hv3, alloc.vec.Vec.deref])

end seedbed_python.parser
