import Proofs.Parser.LambdaSlashStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def slashThen (follow : lambda.Follow) : ListFn := fun source state pos budget => do
  let (r, state1) ←
    lambda.repeat_param_no_default source state budget
      { items := (alloc.vec.Vec.new tree.NodeId), «end» := pos }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val.«end» = pos
    then
      let r1 ← no_match (alloc.vec.Vec tree.NodeId)
      ok (r1, state1)
    else
      let b ← parser.«at» state1 val.«end» token.TokenKind.Slash
      if b
      then
        let i ← val.«end» + 1#usize
        let b1 ← lambda.follows state1 i follow
        if b1
        then
          let i1 ← lambda.Follow.width follow
          let i2 ← i + i1
          let r1 ← matched val.items i2
          ok (r1, state1)
        else
          let r1 ← no_match (alloc.vec.Vec tree.NodeId)
          ok (r1, state1)
      else
        let r1 ← no_match (alloc.vec.Vec tree.NodeId)
        ok (r1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId)))
        (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem slash_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.slash_no_default_then src s pos b follow = slashThen follow src s pos b := by
  unfold lambda.slash_no_default_then slashThen
  rfl

theorem slash_then_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (i : Nat) (follow : lambda.Follow) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hr : Room toks) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit : SeedsFit .lambda_slash_no_default seeds pos.val)
    (hact : ∀ q items e1 e2, (Spec.grammar st).action (specSrc src) (specToks toks)
      .lambda_slash_no_default pos.val q (.alt i (.seq [.list items, .tok e1, followTail follow e2])) =
        .nodes (Spec.nodesOf items))
    (hP : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x) :
    AltSpecV st toks src seeds pos (slashThen follow) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (slashAlt follow)) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .lambda_slash_no_default pos.val nodes
        (.alt i t) hit) := by
  intro s hg hml hm hms
  unfold slashThen lambda.repeat_param_no_default
  step with repeat_nd_loop_step st toks src seeds hr he x f pos hf
    (fun e he' => by
      rcases Nat.eq_or_lt_of_le he' with h | h
      · rw [← h]; exact SeedsFit.lower (rule' := .lambda_param_no_default) hfit (by simp [rank])
      · exact SeedsFit.later (SeedsFit.lower (rule' := .lambda_param_no_default) hfit (by simp [rank])) h)
    hP (toks.val.length - pos.val + 1) s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ [] (by simp only []; scalar_tac)
    (Nat.le_refl _) hp (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r1, s1, g1, g2, g3⟩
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
      | InvalidSyntax o => exact slash_error st src toks follow _ g3
      | TooDeep o => exact slash_none st src toks follow _ _ g3
      | TooLarge => exact g3
  | Continue q =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    by_cases hend : q.«end» = pos
    · simp only [hend, ↓reduceIte]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      have hacc : acc' = [] := by
        by_contra hne
        have := c9 hne
        rw [hend] at this
        exact absurd this (Nat.lt_irrefl _)
      subst hacc
      exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, slash_fail_empty st src toks follow _ _ (by simpa using c10)⟩
    · have hne := hend
      simp only [hend, ↓reduceIte]
      obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
        cases acc' with
        | nil => exact absurd (by scalar_tac) hne
        | cons a rest => exact ⟨a, rest, rfl⟩
      subst hacc
      have hmeans := c7.meansAll
      rw [← c6] at hmeans
      have hsol : NotEof toks q.«end».val := by
        rcases c3 with h | h
        · exact absurd (by scalar_tac) hne
        · exact notEof_of_solid h
      have hqlt : q.«end».val < toks.val.length := notEof_lt he hsol
      have c10' : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos.val
          (.ok (.list (a' :: rest)) q.«end».val) := by simpa using c10
      have ht1 : s1.tokens = toks := g1.1
      step with at_kind_spec s1 q.«end» .Slash
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 q.«end».val .Slash ht1 hlt hkk
        step as ⟨i0, hi0⟩
        step with follows_exact s1 i0 follow as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
          have hk2 := kindAt_of_at _ s1 i0.val (followKind follow) ht1 hlt2 hkk2
          rw [hi0] at hk2
          have hlt2' : i0.val < toks.val.length := by rw [← ht1]; exact hlt2
          step with follow_width_exact follow as ⟨w, hw⟩
          have hw1 : w.val ≤ 1 := by rw [hw]; cases follow <;> simp [followEnd]
          step as ⟨i2, hi2⟩
          step as ⟨r2, hr2⟩
          subst hr2
          have hi2' : i2.val = followEnd follow (q.«end».val + 1) := by
            rw [hi2, hw, hi0]; cases follow <;> simp [followEnd]
          refine ⟨g1, g2, ⟨by rw [hi2']; cases follow <;> simp [followEnd] <;> scalar_tac,
            by rw [hi2']; cases follow <;> simp [followEnd] <;> scalar_tac,
            Or.inl (by have := c1.1; rw [c6]; rw [hi2']; cases follow <;> simp [followEnd] <;> scalar_tac), ?_⟩,
            ?_, ⟨c4, c5⟩, ⟨.seq [.list (a' :: rest), .tok q.«end».val, followTail follow (q.«end».val + 1)],
              ?_, Spec.nodesOf (a' :: rest), hact _ _ _ _, ?_⟩⟩
          · exact fun id hid => by simpa [viewOf, treeView] using MeansAll.lt hmeans id hid
          · unfold SolidL NotEof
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
              simp [hkk'' (q.«end».val + 1) (by scalar_tac) hi0.symm]
            · refine ⟨by simp [followEnd], by simp [followEnd]; scalar_tac, ?_⟩
              simp only [followEnd, Nat.add_sub_cancel]
              have hkk' : (toks.val[q.«end».val]'hqlt).kind = .Slash := by
                simpa [ht1] using hkk
              simp [hkk']
          · simp only [hi2']
            exact slash_ok st src toks follow _ _ a' rest c10' hk' hk2
          · exact hmeans
        · rename_i hb2
          have hk2 := kindAt_of_not_at _ s1 i0.val (followKind follow) ht1 (fun h => hb2 (hbb2.mpr h))
          rw [hi0] at hk2
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
          exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, slash_fail_follow st src toks follow _ _ a' rest c10' hk' hk2⟩
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 q.«end».val .Slash ht1 (fun h => hb (hbb.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, slash_fail_slash st src toks follow _ _ a' rest c10' hk'⟩

def slashBody : ListFn := orElseV (slashThen .Comma) (slashThen .Colon)

theorem parse_lambda_slash_no_default_eq :
    lambda.parse_lambda_slash_no_default = viaDescendL slashBody := by
  funext src s pos x
  unfold lambda.parse_lambda_slash_no_default viaDescendL slashBody orElseV
  simp only [slash_then_eq]
  rfl

theorem lambda_slash_no_default_body (st : Spec.Stubs) :
    (Spec.grammar st).body .lambda_slash_no_default =
      .choice ([slashAlt .Comma] ++ [slashAlt .Colon]) := rfl

theorem lambda_slash_no_default_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_slash_no_default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_slash_no_default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hP : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x) :
    RawSpecL st toks src .lambda_slash_no_default slashBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold slashBody
  refine raw_of_altV st toks src seeds .lambda_slash_no_default _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseV_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (slashAlt .Comma))
      (slash_then_alt st toks src seeds 0 .Comma pos x _ (by scalar_tac) hr he hp hfit
        (fun q items e1 e2 => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written,
          Spec.spineAction, Spec.lambdaSlashNoDefaultAction, followTail]) hP)
      (last_specV st toks src seeds pos x _ _ _ 1 _
        (slash_then_alt st toks src seeds 1 .Colon pos x _ (by scalar_tac) hr he hp hfit
          (fun q items e1 e2 => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written,
            Spec.spineAction, Spec.lambdaSlashNoDefaultAction, followTail]) hP)))
  rw [chain_run st _ _ .lambda_slash_no_default pos.val [slashAlt .Comma] (slashAlt .Colon)
    (lambda_slash_no_default_not_leftRec st) (lambda_slash_no_default_body st) n]
  rfl

theorem parse_lambda_slash_no_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default c) :
    ListSpec st toks src .lambda_slash_no_default lambda.parse_lambda_slash_no_default b := by
  rw [parse_lambda_slash_no_default_eq]
  exact desc_list_step st toks src .lambda_slash_no_default slashBody b
    (fun c hc => lambda_slash_no_default_raw_step st toks src hr c (hP c hc))

end seedbed_python.parser
