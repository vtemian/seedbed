import Proofs.Parser.LambdaSlashDefSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def slashDefThen (follow : lambda.Follow) : PairFnT SlashWithDefault := fun source state pos budget => do
  let (r, state1) ←
    lambda.repeat_param_no_default source state budget
      { items := (alloc.vec.Vec.new tree.NodeId), «end» := pos }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, state2) ←
      lambda.repeat_param_with_default source state1 budget
        { items := (alloc.vec.Vec.new NameDefaultPair), «end» := val.«end» }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if val1.«end» = val.«end»
      then
        let r2 ← no_match SlashWithDefault
        ok (r2, state2)
      else
        let b ← parser.«at» state2 val1.«end» token.TokenKind.Slash
        if b
        then
          let i ← val1.«end» + 1#usize
          let b1 ← lambda.follows state2 i follow
          if b1
          then
            let value ← action.slash_with_default val.items val1.items
            let i1 ← lambda.Follow.width follow
            let i2 ← i + i1
            let r2 ← matched value i2
            ok (r2, state2)
          else
            let r2 ← no_match SlashWithDefault
            ok (r2, state2)
        else
          let r2 ← no_match SlashWithDefault
          ok (r2, state2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit SlashWithDefault)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit SlashWithDefault)) (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem slash_with_default_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.slash_with_default_then src s pos b follow = slashDefThen follow src s pos b := by
  unfold lambda.slash_with_default_then slashDefThen
  rfl

theorem slash_def_then_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (i : Nat) (follow : lambda.Follow) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hr : Room toks) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfitA : ∀ e : Nat, pos.val ≤ e → SeedsFit .lambda_param_no_default seeds e)
    (hfitB : ∀ e : Nat, pos.val ≤ e → SeedsFit .lambda_param_with_default seeds e)
    (hact : ∀ q a b e1 e2, (Spec.grammar st).action (specSrc src) (specToks toks)
      .lambda_slash_with_default pos.val q
      (.alt i (.seq [.list a, .list b, .tok e1, followTail follow e2])) =
        .slashDefaults (Spec.nodesOf a) (Spec.pairsOf b))
    (hN : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x)
    (hW : SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default x) :
    AltSpecG st toks src seeds pos (slashDefThen follow) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (slashDefAlt follow)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .lambda_slash_with_default pos.val nodes
        (.alt i t) hit) := by
  intro s hg hml hm hms
  unfold slashDefThen lambda.repeat_param_no_default
  step with repeat_nd_loop_step st toks src seeds hr he x f pos hf hfitA hN
    (toks.val.length - pos.val + 1) s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ [] (by simp only []; scalar_tac)
    (Nat.le_refl _) hp (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms
    as ⟨r1, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact sdef_error_A st src toks follow _ g3
      | TooDeep o => exact sdef_none_A st src toks follow _ _ g3
      | TooLarge => exact g3
  | Continue q =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    have hqlt : q.«end».val < toks.val.length := by
      rcases c3 with h | h
      · rw [h]; exact hp
      · exact solidEnd_lt he h
    unfold lambda.repeat_param_with_default
    step with repeat_wd_loop_step st toks src seeds hr he x f q.«end» hf
      (fun e he' => hfitB e (by scalar_tac)) hW
      (toks.val.length - q.«end».val + 1) s1 ⟨alloc.vec.Vec.new NameDefaultPair, q.«end»⟩ []
      (by simp only []; scalar_tac) (Nat.le_refl _) hqlt
      (by unfold NdSeqL; simp [alloc.vec.Vec.new]; scalar_tac) g1 (by rw [g2.1]; exact hml) c4 c5
      as ⟨r2, s2, d1, d2, d3⟩
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨d1, g2.trans d2, trivial, trivial, trivial, ?_⟩
        cases e with
        | InvalidSyntax o => exact sdef_error_B st src toks follow _ _ _ c10 d3
        | TooDeep o => exact sdef_none_B st src toks follow _ _ _ _ c10 d3
        | TooLarge => exact d3
    | Continue q1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      obtain ⟨e1, e2, e3, e4, e5, idsB, accB, e6, e7, e8, e9, e10⟩ := d3
      simp only [] at e1 e2 e3 e6 e8 e9 e10
      have hnewB : (alloc.vec.Vec.new NameDefaultPair).val = [] := rfl
      rw [hnewB, List.nil_append] at e6
      simp only [List.nil_append] at e10
      by_cases hend : q1.«end» = q.«end»
      · simp only [hend, ↓reduceIte]
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit SlashWithDefault))›
        have hacc : accB = [] := by
          by_contra hne
          have := e9 hne
          rw [hend] at this
          exact absurd this (Nat.lt_irrefl _)
        subst hacc
        exact ⟨d1, g2.trans d2, trivial, trivial, ⟨e4, e5⟩,
          sdef_fail_empty st src toks follow _ _ _ _ c10 (by simpa [hend] using e10)⟩
      · simp only [hend, ↓reduceIte]
        obtain ⟨b', rest, hacc⟩ : ∃ b' rest, accB = b' :: rest := by
          cases accB with
          | nil => exact absurd (by have := e8 rfl; scalar_tac) hend
          | cons a rest => exact ⟨a, rest, rfl⟩
        subst hacc
        have hsol : SolidEnd toks q1.«end».val := by
          rcases e3 with h | h
          · exact absurd (by scalar_tac) hend
          · exact h
        have hq1lt : q1.«end».val < toks.val.length := solidEnd_lt he hsol
        have hmA : MeansAll (viewOf s2) ids (Spec.nodesOf acc') := c7.meansAll.grow d2.2
        have hmB : MeansPairs (viewOf s2) idsB (Spec.pairsOf (b' :: rest)) := e7.means
        have e10' : IterAns (StepN st src toks .lambda_param_with_default) toks.val.length []
            q.«end».val (.ok (.list (b' :: rest)) q1.«end».val) := by simpa using e10
        have ht1 : s2.tokens = toks := d1.1
        step with at_kind_spec s2 q1.«end» .Slash
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
        split
        · rename_i hb
          obtain ⟨hlt, hkk⟩ := hbb.mp hb
          have hk' := kindAt_of_at _ s2 q1.«end».val .Slash ht1 hlt hkk
          step as ⟨i0, hi0⟩
          step with follows_exact s2 i0 follow as ⟨bb2, hbb2⟩
          split
          · rename_i hb2
            obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
            have hk2 := kindAt_of_at _ s2 i0.val (followKind follow) ht1 hlt2 hkk2
            rw [hi0] at hk2
            have hlt2' : i0.val < toks.val.length := by rw [← ht1]; exact hlt2
            have hv : action.slash_with_default q.items q1.items = ok ⟨q.items, q1.items⟩ := rfl
            rw [hv]
            simp only [bind_ok]
            step with follow_width_exact follow as ⟨w, hw⟩
            have hw1 : w.val ≤ 1 := by rw [hw]; cases follow <;> simp [followEnd]
            step as ⟨i2, hi2⟩
            step as ⟨r2, hr2⟩
            subst hr2
            have hi2' : i2.val = followEnd follow (q1.«end».val + 1) := by
              rw [hi2, hw, hi0]; cases follow <;> simp [followEnd]
            have hlenv : (viewOf s2).nodes.length = s2.arena.nodes.val.length := by simp [viewOf, treeView]
            have hfl : (⟨q.items, q1.items⟩ : SlashWithDefault).plain_names.val.length +
                (⟨q.items, q1.items⟩ : SlashWithDefault).names_with_defaults.val.length + pos.val ≤ i2.val := by
              rw [hi2']
              have := c1.1
              have := e1.1
              cases follow <;> simp [followEnd] <;> scalar_tac
            refine ⟨d1, g2.trans d2, ⟨by rw [hi2']; cases follow <;> simp [followEnd] <;> scalar_tac,
              by rw [hi2']; cases follow <;> simp [followEnd] <;> scalar_tac, ⟨?_, ?_⟩, ?_⟩, ?_, ⟨e4, e5⟩,
              .seq [.list acc', .list (b' :: rest), .tok q1.«end».val, followTail follow (q1.«end».val + 1)],
              ?_, .slashDefaults (Spec.nodesOf acc') (Spec.pairsOf (b' :: rest)), hact _ _ _ _ _,
              Spec.nodesOf acc', Spec.pairsOf (b' :: rest), rfl, ?_, ?_⟩
            · intro id hid
              have hid' : id ∈ ids := by simpa [c6] using hid
              simpa [hlenv] using MeansAll.lt hmA id hid'
            · intro pr hpr
              have hpr' : pr ∈ idsB := by simpa [e6] using hpr
              simpa [hlenv] using hmB.bound pr hpr'
            · exact hfl
            · unfold SolidG
              simp only [hi2']
              cases follow
              · refine ⟨by simp [followEnd], by simp [followEnd]; scalar_tac, ?_⟩
                simp only [followEnd, Nat.add_sub_cancel]
                have hkk' : (toks.val[i0.val]'hlt2').kind = .Comma := by
                  simpa [ht1, followKind] using hkk2
                have hkk'' : ∀ (j : Nat) (hj : j < toks.val.length), j = i0.val →
                    (toks.val[j]).kind = .Comma := by
                  intro j hj h
                  subst h
                  exact hkk'
                simp [hkk'' (q1.«end».val + 1) (by scalar_tac) hi0.symm, Spec.isLayoutKind]
              · refine ⟨by simp [followEnd], by simp [followEnd]; scalar_tac, ?_⟩
                simp only [followEnd, Nat.add_sub_cancel]
                have hkk' : (toks.val[q1.«end».val]'hq1lt).kind = .Slash := by
                  simpa [ht1] using hkk
                simp [hkk', Spec.isLayoutKind]
            · simp only [hi2']
              exact sdef_ok st src toks follow _ _ _ acc' b' rest c10 e10' hk' hk2
            · show MeansAll _ q.items.val _
              rw [c6]; exact hmA
            · show MeansPairs _ q1.items.val _
              rw [e6]; exact hmB
          · rename_i hb2
            have hk2 := kindAt_of_not_at _ s2 i0.val (followKind follow) ht1 (fun h => hb2 (hbb2.mpr h))
            rw [hi0] at hk2
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit SlashWithDefault))›
            exact ⟨d1, g2.trans d2, trivial, trivial, ⟨e4, e5⟩,
              sdef_fail_follow st src toks follow _ _ _ acc' b' rest c10 e10' hk' hk2⟩
        · rename_i hb
          have hk' := kindAt_of_not_at _ s2 q1.«end».val .Slash ht1 (fun h => hb (hbb.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit SlashWithDefault))›
          exact ⟨d1, g2.trans d2, trivial, trivial, ⟨e4, e5⟩,
            sdef_fail_slash st src toks follow _ _ _ acc' b' rest c10 e10' hk'⟩

end seedbed_python.parser
