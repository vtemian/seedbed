import Proofs.Parser.CmpLoop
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


theorem compare_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat)
    (hact : ∀ q a pairs, (Spec.grammar st).action (specSrc src) (specToks toks) .comparison pos.val q
      (.alt 0 (.seq [.val (.node a), .list pairs])) =
        .node (.compare a (Spec.cmpOps pairs) (Spec.cmpExprs pairs) (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit .bitwise_or seeds pos.val) (hfitP : SeedsFit .compare_op_bitwise_or_pair seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or y)
    (hP : PairSpec st toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair y) :
    AltSpec st toks src seeds pos compareFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n cmpAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .comparison pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold compareFn
  unfold expression.compare
  step with hB seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .bitwise_or _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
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
      cases e <;> exact exit_ref st _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref st _ _ _ _ _ _ hAA (by simp)⟩
    | some left =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with repeat_pairs_step st toks src seeds hr he y f left.«end» hf
        (fun e he' => by
          rcases Nat.eq_or_lt_of_le (Nat.le_trans g31 he') with h | h
          · rw [← h]; exact hfitP
          · exact SeedsFit.later hfitP h)
        hP s1 ⟨alloc.vec.Vec.new tree.CmpOperator, alloc.vec.Vec.new tree.NodeId, left.«end»⟩ []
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
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o => exact lift_ref st _ _ _ _ _ _ _ _ _ hev (plusP_error st src toks _ _ _ b3)
          | TooDeep o => exact lift_ref st _ _ _ _ _ _ _ _ _ hev (plusP_none st src toks _ _ _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ops2, ids, acc', c6, c6b, c9, c7, c8⟩ := b3
        simp only [] at c1 c2 c3 c6 c6b c8
        simp only []
        split
        · rename_i heq
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          have hids : ids = [] := by
            by_contra hne'
            have := c9 hne'
            scalar_tac
          have hacc : acc' = [] := (CollectsP.nil_iff c7).mp hids
          subst hacc
          refine ⟨b1, g2.trans b2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
          exact lift_ref_ev st _ _ _ _ _ _ _ _ hev (plusP_fail st src toks _ _ _ _ (by simpa using c8))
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
                  .seq [.val (.node av), .list (a' :: rest)],
                  lift_ref_ev st _ _ _ _ _ _ _ _ hev (plusP_ok st src toks _ _ _ _ _ _ c8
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
