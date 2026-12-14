import Proofs.Parser.CompClause
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def clTail (isA : U32) (state3 : Parser) (target iter : tree.NodeId) (body : alloc.vec.Vec tree.NodeId)
    (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r3, state4) ← action.add_list state3 s
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    action.finish state4 (tree.NodeKind.Comprehension { target := target, iter := iter, ifs := val3, is_async := isA })
      pos after
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state4)

def clLoopRun (isA : U32) (source : Slice U8) (state2 : Parser) (budget : Usize) (tgt iter : tree.NodeId)
    (iterEnd pos : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r2, state3) ←
    comprehension.repeat_if_condition source state2 budget
      { items := (alloc.vec.Vec.new tree.NodeId), «end» := iterEnd }
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    clTail isA state3 tgt iter val2.items pos val2.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state3)

def clAfterIn (isA : U32) (source : Slice U8) (state1 : Parser) (budget : Usize) (tgt : tree.NodeId)
    (tend pos : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let i ← tend + 1#usize
  let (r1, state2) ← expression.parse_disjunction source state1 i budget
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← no_match tree.NodeId
      ok (r2, state2)
    | some iter => clLoopRun isA source state2 budget tgt iter.value iter.«end» pos
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

def clBody (isA : U32) : RuleFn := fun source state pos budget => do
  let target_pos ← if isA = 1#u32 then pos + 2#usize else pos + 1#usize
  let (r, state1) ← target.parse_star_targets source state target_pos budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, state1)
    | some tgt =>
      let b ← parser.«at» state1 tgt.«end» token.TokenKind.KwIn
      if b
      then clAfterIn isA source state1 budget tgt.value tgt.«end» pos
      else
        let r1 ← no_match tree.NodeId
        ok (r1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem clause_after_for_eq (isA : U32) :
    (fun src s pos x => comprehension.clause_after_for src s pos x isA) = clBody isA := by
  funext src s pos x
  rw [comprehension.clause_after_for]
  unfold clBody clAfterIn clLoopRun clTail
  rfl

theorem cl_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (isA : U32) (s1 : Parser)
    (tt ii : tree.NodeId) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize)
    (hg : Good toks s1) (hlt : pos.val < after.val) (hle : after.val ≤ toks.val.length)
    (tv iv : Spec.Node) (vs : List Spec.Node) (hmt : Means (viewOf s1) tt tv) (hmi : Means (viewOf s1) ii iv)
    (hmv : MeansAll (viewOf s1) body.val vs) :
    clTail isA s1 tt ii body pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, after⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.comprehension tv iv vs isA.val
          (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
            (toks.val[after.val - 1]'(by scalar_tac)).range.«end»⟩))) ⦄ := by
  unfold clTail
  step with add_list_content toks s1 (alloc.vec.Vec.deref body) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := g4 e rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨e2, st2, ln2⟩ := g5 val2 rfl
    step with finish_range toks s2 (tree.NodeKind.Comprehension ⟨tt, ii, val2, isA⟩) pos after g1 hr hlt hle
      as ⟨r4, s4, f1, f2, f3, f4⟩
    have hgrow : (viewOf s1).Sub (viewOf s2) := by
      rw [e2]
      exact ⟨List.prefix_refl _, by simp, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
    · exact ⟨f1, g2.trans f2, by rw [f3, g3], Or.inl ⟨rfl, hlen⟩⟩
    · refine ⟨f1, g2.trans f2, by rw [f3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
      · rw [viewOf_nodes hv]
        simp [hid]
      · rw [hv]
        obtain ⟨K, hK⟩ := hmv.grow hgrow
        obtain ⟨k1, hk1⟩ := hmt.grow hgrow
        obtain ⟨k2, hk2⟩ := hmi.grow hgrow
        refine compr_means (viewOf s2) id tt ii val2 _ body.val isA tv iv vs (max K (max k1 k2))
          (by simpa [viewOf, treeView] using hid) ?_
          (meaning_le_gen (View.Sub.refl _) k1 _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ _ hk1)
          (meaning_le_gen (View.Sub.refl _) k2 _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) _ _ hk2)
          (hK _ (Nat.le_max_left _ _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this

theorem star_wrap (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (i : Nat)
    (pre : List (Spec.PTree Spec.Value)) (tp qe f : Nat) (tv : Spec.Node)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsa : SpecAns st src toks .star_targets tp (.matched (.node tv) qe))
    (hk : Spec.kindAt toks qe = some .KwIn)
    (h : Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] (qe + 1) .disjunction).bind
      (kxC st src toks i n [ifsStar] (pre ++ [.val (.node tv), .tok qe, .empty]))) f Q L r) :
    Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] tp .star_targets).bind
      (kx st src toks i n clauseTail pre)) f Q L r := by
  refine cc_ok st src toks .star_targets tp qe f tv (fun n => kx st src toks i n clauseTail pre) hsa ?_
  have hF2 : (fun n => kx st src toks i n clauseTail pre (.ok (.val (.node tv)) qe)) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] (qe + 1) .disjunction).bind
        (kxC st src toks i n [ifsStar] (pre ++ [.val (.node tv), .tok qe, .empty])) := by
    funext n
    simp only [kx, clauseTail]
    rw [SQx_tok]
    simp only [hk, ↓reduceIte]
    rw [SQx_cut, SQCx_ref]
    simp [List.append_assoc]
  show Agree (fun n => kx st src toks i n clauseTail pre (.ok (.val (.node tv)) qe)) f Q L r
  rw [hF2]
  exact h


theorem cl_loop_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (isA : U32) (i : Nat) (pre : List (Spec.PTree Spec.Value))
    (hact : ∀ (toks : List Spec.Tok) (p q a : Nat) (tv iv : Spec.Node) (ifs : List (Spec.PTree Spec.Value)),
      (Spec.grammar st).action (specSrc src) toks .for_if_clause p q
        (.alt i (.seq (pre ++ [.val (.node tv), .tok a, .empty, .val (.node iv), .list ifs]))) =
        .node (.comprehension tv iv (Spec.seconds ifs) isA.val (Spec.extra toks p q)))
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .for_if_clause seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hD : RuleSpec st toks src .disjunction expression.parse_disjunction x)
    (tgt iter : tree.NodeId) (tv iv : Spec.Node) (qe : Nat) (iterEnd : Usize)
    (hpe : pos.val < iterEnd.val) (hle : iterEnd.val ≤ toks.val.length) (hso : SolidEnd toks iterEnd.val)
    (s2 : Parser) (hg : Good toks s2) (hml : s2.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hmt : Means (viewOf s2) tgt tv) (hmi : Means (viewOf s2) iter iv) :
    clLoopRun isA src s2 x tgt iter iterEnd pos ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQCx st (specSrc src) (specToks toks) i n [ifsStar]
        ((pre ++ [.val (.node tv), .tok qe, .empty]) ++ [.val (.node iv)]) iterEnd.val) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_if_clause pos.val nodes t hit) s2 r s' ⦄ := by
  unfold clLoopRun comprehension.repeat_if_condition
  step with repeat_if_loop_step st toks src seeds hr x f iterEnd
    (fun e he' => tok_then_alt st toks src seeds .KwIf .disjunction expression.parse_disjunction e x f
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
      (SeedsFit.later hfit (by scalar_tac)) hD)
    (toks.val.length - iterEnd.val + 1) s2 ⟨alloc.vec.Vec.new tree.NodeId, iterEnd⟩ []
    (by simp only []; scalar_tac) (Nat.le_refl _)
    (by unfold SeqOk; simp [alloc.vec.Vec.new]; scalar_tac) hso hg hml hm hms as ⟨r3, s3, a1, a2, a3⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      subst_vars
      refine ⟨a1, a2, trivial, trivial, trivial, ?_⟩
      cases err with
      | InvalidSyntax o => exact star_error st toks src i _ _ a3
      | TooDeep o => exact star_none st toks src i _ _ f a3
      | TooLarge => exact a3
  | Continue q' =>
    simp only [unbranch] at hcf2
    subst hcf2
    obtain ⟨d1, d2, d3, d4, d5, ids, acc', d6, d7, d8, d9⟩ := a3
    simp only [] at d1 d2 d3 d4 d5 d6 d7 d9
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at d6
    simp only [List.nil_append] at d9
    obtain ⟨K8, hK8⟩ := d8.mapM
    have hmv : MeansAll (viewOf s3) q'.items.val (Spec.seconds acc') := by
      rw [d6]
      exact ⟨K8, hK8⟩
    have hq1 : iterEnd.val ≤ q'.«end».val := d2
    have hq2 : q'.«end».val ≤ toks.val.length := d1.1
    step with cl_tail_spec toks hr isA s3 tgt iter q'.items pos q'.«end» a1 (by scalar_tac) hq2 tv iv
      (Spec.seconds acc') (hmt.grow a2.2) (hmi.grow a2.2) hmv as ⟨r4, s4, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
    · exact ⟨f1, a2.trans f2, trivial, trivial, trivial, hbig⟩
    · refine ⟨f1, a2.trans f2, ⟨by scalar_tac, hq2, hid⟩, d3,
        ⟨by rw [f3]; exact MemoCorrect.grow d4 f2.2, by rw [f3]; exact d5⟩,
        .alt i (.seq (((pre ++ [.val (.node tv), .tok qe, .empty]) ++ [.val (.node iv)]) ++ [.list acc'])),
        star_ev st toks src i _ iterEnd.val q'.«end».val acc' d9, ?_⟩
      have e : ((pre ++ [Spec.PTree.val (.node tv), .tok qe, .empty]) ++ [Spec.PTree.val (.node iv)]) ++
          [Spec.PTree.list acc'] =
          pre ++ [.val (.node tv), .tok qe, .empty, .val (.node iv), .list acc'] := by simp
      refine ⟨.comprehension tv iv (Spec.seconds acc') isA.val (Spec.extra (specToks toks) pos.val q'.«end».val),
        ?_, ?_⟩
      · show (Spec.grammar st).action (specSrc src) (specToks toks) .for_if_clause pos.val q'.«end».val _ = _
        rw [e]
        exact hact _ _ _ _ tv iv acc'
      · obtain ⟨h0, hlt, hl⟩ := d3
        have hpl : pos.val < toks.val.length := by scalar_tac
        rw [extra_range toks pos.val q'.«end».val hpl hlt h0 hl]
        exact hmean

theorem cl_after_in_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (isA : U32) (i : Nat) (pre : List (Spec.PTree Spec.Value))
    (hact : ∀ (toks : List Spec.Tok) (p q a : Nat) (tv iv : Spec.Node) (ifs : List (Spec.PTree Spec.Value)),
      (Spec.grammar st).action (specSrc src) toks .for_if_clause p q
        (.alt i (.seq (pre ++ [.val (.node tv), .tok a, .empty, .val (.node iv), .list ifs]))) =
        .node (.comprehension tv iv (Spec.seconds ifs) isA.val (Spec.extra toks p q)))
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .for_if_clause seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hD : RuleSpec st toks src .disjunction expression.parse_disjunction x)
    (tgt : tree.NodeId) (tv : Spec.Node) (tend : Usize) (hpt : pos.val < tend.val)
    (hnext : tend.val + 1 < toks.val.length)
    (s1 : Parser) (hg : Good toks s1) (hml : s1.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) (hmt : Means (viewOf s1) tgt tv) :
    clAfterIn isA src s1 x tgt tend pos ⦃ r s' => AltPost st toks src seeds pos
      (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (tend.val + 1) .disjunction).bind
        (kxC st (specSrc src) (specToks toks) i n [ifsStar] (pre ++ [.val (.node tv), .tok tend.val, .empty]))) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_if_clause pos.val nodes t hit) s1 r s' ⦄ := by
  unfold clAfterIn
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = tend.val + 1 := hi1
  step with hD seeds s1 i1 he (SeedsFit.later hfit (by scalar_tac)) hg (by rw [hi1']; exact hnext) hml hm hms
    as ⟨r2, s2, hh⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hh
  rw [hi1'] at c6
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨c1, c2, trivial, trivial, trivial, ?_⟩
      have hKe : ∀ n, kxC st (specSrc src) (specToks toks) i n [ifsStar]
          (pre ++ [.val (.node tv), .tok tend.val, .empty]) .error = some .error := fun n => rfl
      have hh := cc_err st toks src .disjunction (tend.val + 1) f (x.val / 2) hf (viewOf s2)
        (fun n => kxC st (specSrc src) (specToks toks) i n [ifsStar]
          (pre ++ [.val (.node tv), .tok tend.val, .empty])) hKe
        (Q := fun t hit => ActQ st (specSrc src) (specToks toks) .for_if_clause pos.val (viewOf s2) t hit) err c6
      exact hh
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    cases val2 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨c1, c2, trivial, trivial, ⟨c5, c7⟩, cc_none st _ _ _ _ _ (fun n => rfl) c6⟩
    | some iter =>
      simp only []
      obtain ⟨iv, hsd, hmi⟩ := c6
      obtain ⟨h31, h32, h33⟩ := c3
      step with cl_loop_spec st toks src seeds isA i pre hact pos x f hf hfit he hr hD tgt iter.value tv iv tend.val
        iter.«end» (by scalar_tac) h32 c4 s2 c1 (by rw [c2.1]; exact hml) c5 c7 (hmt.grow c2.2) hmi
        as ⟨r3, s3, hh⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hh
      exact ⟨a1, c2.trans a2, a3, a4, a5, cc_ok st _ _ _ _ _ _ iv _ hsd a6⟩

theorem clause_core (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (isA : U32) (d i : Nat) (pre : List (Spec.PTree Spec.Value))
    (hd : (isA = 1#u32 ∧ d = 2) ∨ (isA = 0#u32 ∧ d = 1))
    (hact : ∀ (toks : List Spec.Tok) (p q a : Nat) (tv iv : Spec.Node) (ifs : List (Spec.PTree Spec.Value)),
      (Spec.grammar st).action (specSrc src) toks .for_if_clause p q
        (.alt i (.seq (pre ++ [.val (.node tv), .tok a, .empty, .val (.node iv), .list ifs]))) =
        .node (.comprehension tv iv (Spec.seconds ifs) isA.val (Spec.extra toks p q)))
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .for_if_clause seeds pos.val)
    (he : EndsEof toks) (hpd : pos.val + d < toks.val.length) (hr : Room toks)
    (hS : RuleSpec st toks src .star_targets target.parse_star_targets x)
    (hD : RuleSpec st toks src .disjunction expression.parse_disjunction x) :
    AltSpec st toks src seeds pos (clBody isA) x
      (fun n => SQx st (specSrc src) (specToks toks) i n (.ref .star_targets :: clauseTail) pre (pos.val + d)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_if_clause pos.val nodes t hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  have hd1 : 1 ≤ d := by rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> scalar_tac
  have hpl : pos.val < toks.val.length := by scalar_tac
  obtain ⟨tp, htp, htpv⟩ : ∃ tp : Usize, (if isA = 1#u32 then pos + 2#usize else pos + 1#usize) = ok tp ∧
      tp.val = pos.val + d := by
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨tp, h1, h2⟩ := ok_pred_of_spec (m := pos + 2#usize) (p := fun v => v.val = pos.val + 2) (by step*)
      exact ⟨tp, by simpa using h1, h2⟩
    · obtain ⟨tp, h1, h2⟩ := ok_pred_of_spec (m := pos + 1#usize) (p := fun v => v.val = pos.val + 1) (by step*)
      exact ⟨tp, by simpa using h1, h2⟩
  have hF1 : (fun n => SQx st (specSrc src) (specToks toks) i n (.ref .star_targets :: clauseTail) pre
      (pos.val + d)) = fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] tp.val
        .star_targets).bind (kx st (specSrc src) (specToks toks) i n clauseTail pre) := by
    funext n
    rw [SQx_ref, htpv]
  rw [hF1]
  unfold clBody
  rw [htp]
  simp only [bind_ok]
  step with hS seeds s tp he (SeedsFit.later hfit (by scalar_tac)) hg (by scalar_tac) hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      have hKe : ∀ n, kx st (specSrc src) (specToks toks) i n clauseTail pre .error = some .error := fun n => rfl
      exact cc_err st toks src .star_targets tp.val f (x.val / 2) hf (viewOf s1)
        (fun n => kx st (specSrc src) (specToks toks) i n clauseTail pre) hKe
        (Q := fun t hit => ActQ st (specSrc src) (specToks toks) .for_if_clause pos.val (viewOf s1) t hit) err g6
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, cc_none st _ _ _ _ _ (fun n => rfl) g6⟩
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
        step with cl_after_in_spec st toks src seeds isA i pre hact pos x f hf hfit he hr hD tgt.value tv tgt.«end»
          (by scalar_tac) hnext s1 g1 (by rw [g2.1]; exact hml) g5 g7 hmt as ⟨r2, s2, hh⟩
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hh
        exact ⟨a1, g2.trans a2, a3, a4, a5, star_wrap st _ _ i pre _ _ f tv hsa hk' a6⟩
      · rename_i hbb
        have hk' := kindAt_of_not_at toks s1 tgt.«end».val .KwIn g1.1 (fun h => hbb (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, cc_ev st _ _ _ _ _ tv _ hsa
          (eventually_const (fun n => by simp [kx, clauseTail, SQx_tok, hk']))⟩

def clDisp : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.KwAsync
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.KwFor
    if b1
    then clBody 1#u32 source state pos val
    else
      let r1 ← no_match tree.NodeId
      ok (r1, state)
  else
    let b1 ← parser.«at» state pos token.TokenKind.KwFor
    if b1
    then clBody 0#u32 source state pos val
    else
      let r1 ← no_match tree.NodeId
      ok (r1, state)

theorem parse_for_if_clause_eq : comprehension.parse_for_if_clause = viaDescend clDisp := by
  funext src s pos x
  have h1 : ∀ a s p x, comprehension.clause_after_for a s p x 1#u32 = clBody 1#u32 a s p x :=
    fun a s p x => congrFun (congrFun (congrFun (congrFun (clause_after_for_eq 1#u32) a) s) p) x
  have h0 : ∀ a s p x, comprehension.clause_after_for a s p x 0#u32 = clBody 0#u32 a s p x :=
    fun a s p x => congrFun (congrFun (congrFun (congrFun (clause_after_for_eq 0#u32) a) s) p) x
  unfold comprehension.parse_for_if_clause viaDescend clDisp
  simp only [h1, h0]
  rfl

def clAlt0 : Spec.Peg Spec.Rule := .seq (.tok .KwAsync :: .tok .KwFor :: .ref .star_targets :: clauseTail)

def clAlt1 : Spec.Peg Spec.Rule := .seq (.tok .KwFor :: .ref .star_targets :: clauseTail)

theorem clause_body (st : Spec.Stubs) : (Spec.grammar st).body .for_if_clause =
    .choice ([clAlt0] ++ [clAlt1]) := rfl

theorem clause_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .for_if_clause = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem clause_action (st : Spec.Stubs) (pre : List (Spec.PTree Spec.Value)) (i : Nat) (isA : U32)
    (hi : (i = 0 ∧ isA = 1#u32 ∧ ∃ a b, pre = [.tok a, .tok b]) ∨ (i = 1 ∧ isA = 0#u32 ∧ ∃ a, pre = [.tok a])) :
    ∀ (toks : List Spec.Tok) (p q a : Nat) (tv iv : Spec.Node) (ifs : List (Spec.PTree Spec.Value)),
      (Spec.grammar st).action (specSrc src) toks .for_if_clause p q
        (.alt i (.seq (pre ++ [.val (.node tv), .tok a, .empty, .val (.node iv), .list ifs]))) =
        .node (.comprehension tv iv (Spec.seconds ifs) isA.val (Spec.extra toks p q)) := by
  intro toks p q a tv iv ifs
  rcases hi with ⟨rfl, rfl, c, d, rfl⟩ | ⟨rfl, rfl, c, rfl⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.forIfClauseAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.forIfClauseAction]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)

theorem clause_fail_alt1 (hn : Spec.kindAt toks p ≠ some .KwFor) :
    (cx st src toks p n clAlt1).bind (chooseNext 1 (some .fail)) = some .fail := by
  simp [cx_seq, clAlt1, SQ_tok, hn, chooseNext]

theorem clause_F_async (hA : Spec.kindAt toks p = some .KwAsync) (hF : Spec.kindAt toks (p + 1) = some .KwFor) :
    (cx st src toks p n clAlt0).bind (chooseNext 0 ((cx st src toks p n clAlt1).bind (chooseNext 1 (some .fail)))) =
      SQx st src toks 0 n (.ref .star_targets :: clauseTail) [.tok p, .tok (p + 1)] (p + 2) := by
  rw [clause_fail_alt1 st src toks p n (by simp [hA])]
  simp [cx_seq, clAlt0, SQ_tok, hA, hF, SQx]

theorem clause_F_async_no (hA : Spec.kindAt toks p = some .KwAsync) (hF : Spec.kindAt toks (p + 1) ≠ some .KwFor) :
    (cx st src toks p n clAlt0).bind (chooseNext 0 ((cx st src toks p n clAlt1).bind (chooseNext 1 (some .fail)))) =
      some .fail := by
  rw [clause_fail_alt1 st src toks p n (by simp [hA])]
  simp [cx_seq, clAlt0, SQ_tok, hA, hF, chooseNext]

theorem clause_F_for (hA : Spec.kindAt toks p = some .KwFor) :
    (cx st src toks p n clAlt0).bind (chooseNext 0 ((cx st src toks p n clAlt1).bind (chooseNext 1 (some .fail)))) =
      SQx st src toks 1 n (.ref .star_targets :: clauseTail) [.tok p] (p + 1) := by
  simp [cx_seq, clAlt0, clAlt1, SQ_tok, hA, SQx, chooseNext]

theorem clause_F_none (hA : Spec.kindAt toks p ≠ some .KwFor) (hB : Spec.kindAt toks p ≠ some .KwAsync) :
    (cx st src toks p n clAlt0).bind (chooseNext 0 ((cx st src toks p n clAlt1).bind (chooseNext 1 (some .fail)))) =
      some .fail := by
  simp [cx_seq, clAlt0, clAlt1, SQ_tok, hA, hB, chooseNext]

end

theorem clause_disp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .for_if_clause seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hS : RuleSpec st toks src .star_targets target.parse_star_targets x)
    (hD : RuleSpec st toks src .disjunction expression.parse_disjunction x) :
    AltSpec st toks src seeds pos clDisp x
      (fun n => (cx st (specSrc src) (specToks toks) pos.val n clAlt0).bind
        (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n clAlt1).bind (chooseNext 1 (some .fail)))))
      f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_if_clause pos.val nodes t hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold clDisp
  step with at_kind_spec s pos .KwAsync (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bA, hbA⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbA.mp hb
    have hkA := kindAt_of_at toks s pos.val .KwAsync ht hlt hk
    have hn1 := next_lt_at he ht hlt hk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with at_kind_spec s i .KwFor (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨bF, hbF⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hk2⟩ := hbF.mp hb2
      have hkF := kindAt_of_at toks s i.val .KwFor ht hlt2 hk2
      rw [hi'] at hkF
      have hn2 := next_lt_at he ht hlt2 hk2 (by simp)
      rw [hi'] at hn2
      have hFe : (fun n => (cx st (specSrc src) (specToks toks) pos.val n clAlt0).bind
          (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n clAlt1).bind (chooseNext 1 (some .fail))))) =
          fun n => SQx st (specSrc src) (specToks toks) 0 n (.ref .star_targets :: clauseTail)
            [.tok pos.val, .tok (pos.val + 1)] (pos.val + 2) := by
        funext n
        exact clause_F_async st _ _ pos.val n hkA hkF
      rw [hFe]
      exact clause_core st toks src seeds 1#u32 2 0 [.tok pos.val, .tok (pos.val + 1)] (Or.inl ⟨rfl, rfl⟩)
        (clause_action st _ 0 _ (Or.inl ⟨rfl, rfl, _, _, rfl⟩)) pos x f hf hfit he (by scalar_tac) hr hS hD
        s hg hml hm hms
    · rename_i hb2
      have hkF := kindAt_of_not_at toks s i.val .KwFor ht (fun h => hb2 (hbF.mpr h))
      rw [hi'] at hkF
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => clause_F_async_no st _ _ pos.val n hkA hkF)⟩
  · rename_i hb
    have hkA := kindAt_of_not_at toks s pos.val .KwAsync ht (fun h => hb (hbA.mpr h))
    step with at_kind_spec s pos .KwFor (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨bF, hbF⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hk2⟩ := hbF.mp hb2
      have hkF := kindAt_of_at toks s pos.val .KwFor ht hlt2 hk2
      have hn2 := next_lt_at he ht hlt2 hk2 (by simp)
      have hFe : (fun n => (cx st (specSrc src) (specToks toks) pos.val n clAlt0).bind
          (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n clAlt1).bind (chooseNext 1 (some .fail))))) =
          fun n => SQx st (specSrc src) (specToks toks) 1 n (.ref .star_targets :: clauseTail)
            [.tok pos.val] (pos.val + 1) := by
        funext n
        exact clause_F_for st _ _ pos.val n hkF
      rw [hFe]
      exact clause_core st toks src seeds 0#u32 1 1 [.tok pos.val] (Or.inr ⟨rfl, rfl⟩)
        (clause_action st _ 1 _ (Or.inr ⟨rfl, rfl, _, rfl⟩)) pos x f hf hfit he hn2 hr hS hD
        s hg hml hm hms
    · rename_i hb2
      have hkF := kindAt_of_not_at toks s pos.val .KwFor ht (fun h => hb2 (hbF.mpr h))
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => clause_F_none st _ _ pos.val n hkF hkA)⟩

theorem clause_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hS : RuleSpec st toks src .star_targets target.parse_star_targets x)
    (hD : RuleSpec st toks src .disjunction expression.parse_disjunction x) :
    RawSpec st toks src .for_if_clause clDisp x := by
  intro seeds s pos he hfit hg _ hml hm hms
  refine raw_of_alt st toks src seeds .for_if_clause _ x pos s _ (fun n => ?_) hg hml hm hms
    (clause_disp_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hS hD)
  rw [chain_run st _ _ .for_if_clause pos.val [clAlt0] clAlt1 (clause_not_leftRec st) (clause_body st) n]
  rfl

theorem parse_for_if_clause_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .star_targets target.parse_star_targets c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .disjunction expression.parse_disjunction c) :
    RuleSpec st toks src .for_if_clause comprehension.parse_for_if_clause b := by
  rw [parse_for_if_clause_eq]
  exact desc_rule_step st toks src .for_if_clause clDisp b (fun c hc =>
    clause_raw_step st toks src hr c (hS c hc) (hD c hc))

end seedbed_python.parser
