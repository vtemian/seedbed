import Proofs.Parser.PairCompare
import Proofs.Parser.CmpLoop
import Proofs.Parser.CachedArgument
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def cmpAlt : Spec.Peg Spec.Rule := .seq [.ref .bitwise_or, .plus (.ref .compare_op_bitwise_or_pair)]

def compareFn : RuleFn := fun src s pos x => expression.compare src s pos x

theorem iterAns_nil_end_gen (stp : Nat → Nat → Option (Spec.Res Spec.Value)) (len e e' : Nat)
    (h : IterAns stp len [] e (.ok (.list []) e')) : e' = e := by
  obtain ⟨n₀, hn⟩ := h
  have h1 := hn n₀ (len - e + 1) (Nat.le_refl _) (Nat.lt_succ_self _)
  rcases iterate_list_end _ _ _ _ _ _ h1 with ⟨-, h2⟩ | h2
  · exact h2
  · exact absurd h2 (by simp)

theorem compare_means (l : View) (id left : tree.NodeId) (opsl : tree.CmpOperatorList) (cl : tree.NodeList)
    (lv : Spec.Node) (ops : List tree.CmpOperator) (cids : List tree.NodeId) (cvs : List Spec.Node)
    (range : text.TextRange) (k : Nat) (hid : id.val = l.nodes.length)
    (hl : meaning l k left = some lv) (hops : slice l.ops opsl.start.val opsl.len.val = some ops)
    (hcl : slice l.lists cl.start.val cl.len.val = some cids) (hm : cids.mapM (meaning l k) = some cvs) :
    Means (l.push ⟨.Expr (.Compare left opsl cl), range⟩) id (.compare lv ops cvs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : cids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Compare left opsl cl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some cvs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.Compare left opsl cl), range⟩) k a) cids cvs hm
  have hl' : meaning ⟨l.nodes ++ [⟨.Expr (.Compare left opsl cl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k left = some lv :=
    meaning_le (View.Sub.push l ⟨.Expr (.Compare left opsl cl), range⟩) k left lv hl
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hl', hops, hcl, Option.bind_some, hm']
  rfl

def NoCmp (s : Parser) (pos : Usize) : Prop :=
  ∀ k, CmpKind k → ¬ ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k

private theorem cmp_guard_step (s : Parser) (pos : Usize) (k : token.TokenKind)
    {next : Result Bool} {P : Prop} (hk : CmpKind k)
    (hn : (¬ ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k) →
      next ⦃ b => b = true → P ⦄) :
    (do let b ← parser.«at» s pos k
        if b then ok false else next) ⦃ b => b = true → P ⦄ := by
  step with at_cmp_spec s pos k hk as ⟨b, hb⟩
  split
  · simp
  · rename_i h
    exact hn (fun h' => h (hb.mpr h'))

@[step]
theorem can_skip_comparison_spec (s : Parser) (pos y : Usize) :
    expression.can_skip_comparison s pos y ⦃ b => b = true → 1 < y.val ∧ NoCmp s pos ⦄ := by
  unfold expression.can_skip_comparison
  split
  · rename_i hy
    refine cmp_guard_step s pos .EqEqual (by simp [CmpKind]) (fun h0 => ?_)
    refine cmp_guard_step s pos .NotEqual (by simp [CmpKind]) (fun h1 => ?_)
    refine cmp_guard_step s pos .LessEqual (by simp [CmpKind]) (fun h2 => ?_)
    refine cmp_guard_step s pos .Less (by simp [CmpKind]) (fun h3 => ?_)
    refine cmp_guard_step s pos .GreaterEqual (by simp [CmpKind]) (fun h4 => ?_)
    refine cmp_guard_step s pos .Greater (by simp [CmpKind]) (fun h5 => ?_)
    refine cmp_guard_step s pos .KwNot (by simp [CmpKind]) (fun h6 => ?_)
    refine cmp_guard_step s pos .KwIn (by simp [CmpKind]) (fun h7 => ?_)
    step with at_cmp_spec s pos .KwIs (by simp [CmpKind]) as ⟨b, hb⟩
    intro ht
    have h8 : ¬ ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = .KwIs :=
      fun h => of_decide_eq_true ht (hb.mpr h)
    refine ⟨by scalar_tac, fun k hk => ?_⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp

private def NoPair (src : Slice U8) (s : Parser) (pos x : Usize) (g : PairFn) : Prop :=
  g src s pos x ⦃ r s' => r = .Ok none ∧ s' = s ⦄

private theorem no_pair_or {src : Slice U8} {s : Parser} {pos x : Usize} {f g : PairFn}
    (hf : NoPair src s pos x f) (hg : NoPair src s pos x g) : NoPair src s pos x (orElseP f g) := by
  unfold NoPair at hf hg ⊢
  unfold orElseP
  step with hf as ⟨r, s1, hr, hs⟩
  subst hr hs
  step as ⟨cf, hcf⟩
  cases cf with
  | Break e =>
    cases e with
    | Ok y => exact nomatch y
    | Err e => simp [unbranch] at hcf
  | Continue y =>
    simp only [unbranch, core.result.Result.Ok.injEq] at hcf
    subst hcf
    exact hg

private theorem no_pair_leaf (src : Slice U8) (s : Parser) (pos x : Usize)
    (hx : 0 < x.val) (hn : NoCmp s pos) (which : expression.Compare) :
    NoPair src s pos x (viaDescendP (cmpBody which)) := by
  unfold NoPair
  refine viaDescendP_pos _ src s pos x hx (fun y _ => ?_)
  unfold cmpBody
  have ht : expression.compare_first_token which ⦃ k => CmpKind k ⦄ := by
    cases which <;> simp [expression.compare_first_token, CmpKind]
  step with ht as ⟨k, hk⟩
  step with at_cmp_spec s pos k hk as ⟨b, hb⟩
  split
  · exact absurd (hb.mp ‹b = true›) (hn k hk)
  · step*

private theorem no_pair (src : Slice U8) (s : Parser) (pos y : Usize)
    (hy : 1 < y.val) (hn : NoCmp s pos) :
    expression.parse_compare_op_bitwise_or_pair src s pos y ⦃ r s' => r = .Ok none ∧ s' = s ⦄ := by
  rw [parse_compare_op_bitwise_or_pair_eq]
  refine viaDescendP_pos compareOpBody src s pos y (by scalar_tac) (fun x hx => ?_)
  change NoPair src s pos x compareOpBody
  unfold compareOpBody
  rw [parse_eq_bitwise_or_eq, parse_noteq_bitwise_or_eq, parse_lte_bitwise_or_eq,
    parse_lt_bitwise_or_eq, parse_gte_bitwise_or_eq, parse_gt_bitwise_or_eq,
    parse_notin_bitwise_or_eq, parse_in_bitwise_or_eq, parse_isnot_bitwise_or_eq,
    parse_is_bitwise_or_eq]
  have h := no_pair_leaf src s pos x (by scalar_tac) hn
  exact no_pair_or (h .Eq) (no_pair_or (h .NotEq) (no_pair_or (h .LtE)
    (no_pair_or (h .Lt) (no_pair_or (h .GtE) (no_pair_or (h .Gt)
      (no_pair_or (h .NotIn) (no_pair_or (h .In) (no_pair_or (h .IsNot) (h .Is)))))))))

private theorem compare_pair_stop (src : Slice U8) (s : Parser) (pos y : Usize)
    (hy : 1 < y.val) (hn : NoCmp s pos) (ops : alloc.vec.Vec tree.CmpOperator)
    (ids : alloc.vec.Vec tree.NodeId) :
    expression.repeat_compare_pair_loop src s y ⟨ops, ids, pos⟩ =
      ok (.Ok ⟨ops, ids, pos⟩, s) := by
  obtain ⟨⟨r, s'⟩, he, rfl, rfl⟩ := result_witness (no_pair src s pos y hy hn)
  unfold expression.repeat_compare_pair_loop
  simp [he, core.result.Result.Insts.CoreOpsTry.branch]

theorem compare_tail_eq (src : Slice U8) (s : Parser) (pos y : Usize) (left : Hit tree.NodeId) :
    expression.compare_tail src s pos y left = (do
      let (r, s1) ← expression.repeat_compare_pair src s y
        ⟨alloc.vec.Vec.new tree.CmpOperator, alloc.vec.Vec.new tree.NodeId, left.«end»⟩
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue pairs =>
        if pairs.«end» = left.«end» then ok (core.result.Result.Ok (some left), s1)
        else
          expression.finish_compare s1 left.value (alloc.vec.Vec.deref pairs.ops)
            (alloc.vec.Vec.deref pairs.comparators) (pos, pairs.«end»)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (err, s1)) := by
  unfold expression.compare_tail expression.repeat_compare_pair
  conv => rhs; unfold expression.repeat_compare_pair_loop
  simp only [Std.bind_assoc]
  congr 1
  funext ⟨r, s1⟩
  rcases r with (_ | ⟨⟨co, ni⟩, e⟩) | err
  · simp [core.result.Result.Insts.CoreOpsTry.branch]
  · by_cases h : e.val ≤ left.«end».val
    · simp [core.result.Result.Insts.CoreOpsTry.branch, h, not_lt_of_ge h]
    have hlt := lt_of_not_ge h
    obtain ⟨skip, hs, hp⟩ := result_witness (can_skip_comparison_spec s1 e y)
    cases skip
    · simp [core.result.Result.Insts.CoreOpsTry.branch, h, hlt, hs, Std.bind_assoc]
      rfl
    · obtain ⟨hy, hn⟩ := hp rfl
      have hstop := compare_pair_stop src s1 e y hy hn
      simp [core.result.Result.Insts.CoreOpsTry.branch, h, hlt, hs, hstop,
        alloc.vec.Vec.push, alloc.vec.Vec.new, show 1 ≤ U32.max by scalar_tac, lift, show e ≠ left.«end» by scalar_tac]
      rfl
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem compare_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat)
    (hact : ∀ q a pairs, Spec.pythonGrammar.action (specSrc src) (specToks toks) .comparison pos.val q
      (.alt 0 (.seq [.val (.node a), .list pairs])) =
        .node (.compare a (Spec.cmpOps pairs) (Spec.cmpExprs pairs) (Spec.extra (specToks toks) pos.val q)))
    (hpass : ∀ q v, Spec.pythonGrammar.action (specSrc src) (specToks toks) .comparison pos.val q
      (.alt 1 (.seq [.val (.node v)])) = .node v)
    (hfit : SeedsFit .bitwise_or seeds pos.val) (hfitP : SeedsFit .compare_op_bitwise_or_pair seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hB : RuleSpec toks src .bitwise_or expression.parse_bitwise_or y)
    (hP : PairSpec toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair y) :
    AltSpec toks src seeds pos compareFn y
      (fun n => (cx (specSrc src) (specToks toks) pos.val n cmpAlt).bind (chooseNext 0
        ((cx (specSrc src) (specToks toks) pos.val n (passAlt .bitwise_or)).bind
          (chooseNext 1 (some .fail))))) f
      (ActQ (specSrc src) (specToks toks) .comparison pos.val) := by
  intro s hg hml hm hms
  unfold compareFn
  unfold expression.compare
  step with hB seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le _ _ .bitwise_or _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
  have hmono := cx_mono (specSrc src) (specToks toks) pos.val cmpAlt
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
      refine ⟨g1, g2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
      cases e <;> exact exit_ref _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, agree_next hmono ?_ (agree_last ?_)⟩
      · exact exit_ref _ _ _ _ _ _ (Q := fun _ _ => True) hAA (by simp)
      · exact exit_ref _ _ _ _ _ _ hAA (by simp)
    | some left =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have ⟨g31, g32, g33⟩ := g3
      have hfitE : ∀ e : Nat, left.«end».val ≤ e → SeedsFit .compare_op_bitwise_or_pair seeds e := by
        intro e he'
        rcases Nat.eq_or_lt_of_le (Nat.le_trans g31 he') with h | h
        · rw [← h]; exact hfitP
        · exact SeedsFit.later hfitP h
      step with can_skip_comparison_spec s1 left.«end» y as ⟨skip, hskip⟩
      split
      · rename_i h
        obtain ⟨hy, hn⟩ := hskip h
        simp only [WP.spec_ok]
        have hpair := hP seeds s1 left.«end» he (hfitE _ (Nat.le_refl _)) g1
          (solidEnd_lt he g4) (by rw [g2.1]; exact hml) g5 g7
        obtain ⟨⟨r2, s2⟩, hno, hpost⟩ := WP.spec_exists (WP.spec_and (no_pair src s1 left.«end» y hy hn) hpair)
        obtain ⟨rfl, rfl⟩ := hno
        obtain ⟨_, _, _, _, _, hfail, _⟩ := hpost
        refine ⟨g1, g2, g3, g4, ⟨g5, g7⟩, agree_next hmono ?_ (agree_last ?_)⟩
        · exact lift_ref_ev _ _ _ _ _ _ _ _ hev (plusP_fail src toks _ _ _ _
            (iterAns_fail (StepP src toks) (ev_run hfail)))
        · exact ⟨.seq [.val (.node av)], lift_ref_ev _ _ .bitwise_or [] [] _ _ _ hev
            (eventually_const (fun _ => rfl)), ⟨av, hpass _ _, hmv⟩⟩
      rw [compare_tail_eq]
      step with repeat_pairs_step toks src seeds hr he y f left.«end» hf
        hfitE hP s1 ⟨alloc.vec.Vec.new tree.CmpOperator, alloc.vec.Vec.new tree.NodeId, left.«end»⟩ []
        (Nat.le_refl _) (by unfold PairsOk; simp [alloc.vec.Vec.new]; exact g32) g4 g1
        (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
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
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
          cases e with
          | InvalidSyntax o => exact lift_ref _ _ _ _ _ _ _ _ _ hev (plusP_error src toks _ _ _ b3)
          | TooDeep o => exact lift_ref _ _ _ _ _ _ _ _ _ hev (plusP_none src toks _ _ _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ops2, ids, acc', c6, c6b, c9, c7, c8⟩ := b3
        simp only [] at c1 c2 c3 c6 c6b c8
        simp only []
        split
        · rename_i heq
          simp only [WP.spec_ok]
          have hids : ids = [] := by
            by_contra hne'
            have := c9 hne'
            scalar_tac
          have hacc : acc' = [] := (CollectsP.nil_iff c7).mp hids
          subst hacc
          refine ⟨b1, g2.trans b2, g3.mono b2, g4, ⟨c4, c5⟩, agree_next hmono ?_ (agree_last ?_)⟩
          · exact lift_ref_ev _ _ _ _ _ _ _ _ hev (plusP_fail src toks _ _ _ _ (by simpa using c8))
          · exact ⟨.seq [.val (.node av)], lift_ref_ev _ _ .bitwise_or [] [] _ _ _ hev
              (eventually_const (fun _ => rfl)), ⟨av, hpass _ _, hmv.grow b2.2⟩⟩
        · rename_i hne
          have hids : ids ≠ [] := by
            intro h
            have hacc : acc' = [] := (CollectsP.nil_iff c7).mp h
            subst hacc
            have := iterAns_nil_end_gen _ _ _ _ (by simpa using c8)
            scalar_tac
          obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
            cases acc' with
            | nil => exact absurd ((CollectsP.nil_iff c7).mpr rfl) hids
            | cons a rest => exact ⟨a, rest, rfl⟩
          subst hacc
          have hlt2 := c9 hids
          unfold expression.finish_compare
          step with add_cmp_operators_content toks s2 (alloc.vec.Vec.deref val1.ops) b1 hr as
            ⟨r3, s3, d1, d2, dm, de, dc⟩
          step as ⟨cf2, hcf2⟩
          cases cf2 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e =>
              simp only [unbranch] at hcf2
              subst hcf2
              step*
              subst_vars
              obtain ⟨rfl, hbig⟩ := de _ rfl
              exact ⟨d1, g2.trans (b2.trans d2), trivial, trivial, trivial, hbig⟩
          | Continue nops =>
            simp only [unbranch] at hcf2
            subst hcf2
            simp only []
            obtain ⟨hv3, hs3, hl3⟩ := dc nops rfl
            step with add_list_content toks s3 (alloc.vec.Vec.deref val1.comparators) d1 hr as
              ⟨r4, s4, e1, e2, em, ee, ec⟩
            step as ⟨cf3, hcf3⟩
            cases cf3 with
            | Break residual =>
              cases residual with
              | Ok y => exact nomatch y
              | Err e =>
                simp only [unbranch] at hcf3
                subst hcf3
                step*
                subst_vars
                obtain ⟨rfl, hbig⟩ := ee _ rfl
                exact ⟨e1, g2.trans (b2.trans (d2.trans e2)), trivial, trivial, trivial, hbig⟩
            | Continue ncs =>
              simp only [unbranch] at hcf3
              subst hcf3
              simp only []
              obtain ⟨hv4, hs4, hl4⟩ := ec ncs rfl
              have hlt3 : pos.val < val1.«end».val := by scalar_tac
              step with finish_range toks s4 (.Expr (.Compare left.value nops ncs)) pos val1.«end» e1 hr hlt3
                c1.1 as ⟨r5, s5, f1, f2, f3, f4⟩
              rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
              · exact ⟨f1, g2.trans (b2.trans (d2.trans (e2.trans f2))), trivial, trivial, trivial, hlen⟩
              · obtain ⟨hs0, hs1, hs2⟩ := c3
                have hsub : (viewOf s2).Sub (viewOf s5) := d2.2.trans (e2.2.trans f2.2)
                have hLo : (alloc.vec.Vec.deref val1.ops).val = ops2 := by
                  simp [alloc.vec.Vec.deref, c6, alloc.vec.Vec.new]
                have hLc : (alloc.vec.Vec.deref val1.comparators).val = ids := by
                  simp [alloc.vec.Vec.deref, c6b, alloc.vec.Vec.new]
                obtain ⟨K1, hK1⟩ := hmv.grow (b2.2.trans (d2.2.trans e2.2))
                obtain ⟨K2, hK2⟩ := (c7.grow (d2.2.trans e2.2)).mapM
                have hl1 : meaning (viewOf s4) (max K1 K2) left.value = some av :=
                  meaning_le_gen (View.Sub.refl _) K1 _ (Nat.le_max_left _ _) _ _ hK1
                have hm2 := hK2 (max K1 K2) (Nat.le_max_right _ _)
                have hv3o : (viewOf s3).ops = (viewOf s2).ops ++ ops2 := by rw [hv3, hLo]
                have hv3l : (viewOf s3).lists = (viewOf s2).lists := by rw [hv3]
                have hv4o : (viewOf s4).ops = (viewOf s3).ops := by rw [hv4]
                have hv4l : (viewOf s4).lists = (viewOf s3).lists ++ ids := by rw [hv4, hLc]
                refine ⟨f1, g2.trans (b2.trans (d2.trans (e2.trans f2))), ⟨by scalar_tac, c1.1, by
                  rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
                  ⟨by rw [f3, em, dm]; exact MemoCorrect.grow c4 hsub, by rw [f3, em, dm]; exact c5⟩,
                  agree_first ?_ (by simp)⟩
                refine ⟨.seq [.val (.node av), .list (a' :: rest)],
                  lift_ref_ev _ _ _ _ _ _ _ _ hev (plusP_ok src toks _ _ _ _ _ _ c8
                    (eventually_const (fun n => rfl))),
                  ⟨.compare av (Spec.cmpOps (a' :: rest)) (Spec.cmpExprs (a' :: rest))
                    (Spec.extra (specToks toks) pos.val val1.«end».val), hact _ _ _, ?_⟩⟩
                rw [extra_range toks pos.val val1.«end».val hpl hel hs0 hs2, hn, c7.ops_eq]
                refine compare_means (viewOf s4) id left.value nops ncs av ops2 ids _ _ (max K1 K2) hid hl1 ?_ ?_ hm2
                · rw [hv4o, hv3o, hs3, hl3, hLo]
                  exact slice_append _ _
                · rw [hv4l, hs4, hl4, hLc]
                  exact slice_append _ _

end seedbed_python.parser
