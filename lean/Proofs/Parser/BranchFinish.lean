import Proofs.Parser.DecoratorsRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem while_means (l : View) (id test : tree.NodeId) (bl ol : tree.NodeList) (range : text.TextRange)
    (tv : Spec.Node) (bs os : List Spec.Node) (bids oids : List tree.NodeId) (k : Nat)
    (hid : id.val = l.nodes.length) (ht : meaning l k test = some tv)
    (hsb : slice l.lists bl.start.val bl.len.val = some bids) (hb : bids.mapM (meaning l k) = some bs)
    (hso : slice l.lists ol.start.val ol.len.val = some oids) (ho : oids.mapM (meaning l k) = some os) :
    Means (l.push ⟨.Stmt (.While test bl ol), range⟩) id (.whileStmt tv bs os (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Stmt (.While test bl ol), range⟩
  have ht' : meaning ⟨l.nodes ++ [⟨.Stmt (.While test bl ol), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k test = some tv :=
    meaning_le hsub k test tv ht
  have hb' : bids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.While test bl ol), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some bs :=
    listMapM_le (fun a => meaning_le hsub k a) bids bs hb
  have ho' : oids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.While test bl ol), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some os :=
    listMapM_le (fun a => meaning_le hsub k a) oids os ho
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsb, hso, Option.bind_some, ht', hb', ho']
  rfl

theorem finish_while_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (head : compound.Branch) (orelse : Slice tree.NodeId) (pos e : Usize) (tv : Spec.Node)
    (bs os : List Spec.Node) (hg : Good toks s1)
    (he : e.val ≤ toks.val.length)
    (htv : Means (viewOf s1) head.test tv) (hbm : MeansAll (viewOf s1) head.body.val bs)
    (hom : MeansAll (viewOf s1) orelse.val os) :
    compound.finish_while s1 pos head orelse e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧
      s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.whileStmt tv bs os (Spec.extra (specToks toks) pos.val e.val))) ⦄ := by
  unfold compound.finish_while
  step with add_list_content toks s1 (alloc.vec.Vec.deref head.body) hg hr as ⟨r, s2, g1, g2, g3, g4, g5⟩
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
    obtain ⟨e2, st2, ln2⟩ := g5 val rfl
    step with add_list_content toks s2 orelse g1 hr as ⟨r1, s3, h1, h2, h3, h4, h5⟩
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
      obtain ⟨e3, st3, ln3⟩ := h5 val1 rfl
      step with finish_solid_range toks s3 (.Stmt (.While head.test val val1)) pos e h1 hr as
        ⟨r4, s4, f1, f2, f3, f4⟩
      have hsub13 : (viewOf s1).Sub (viewOf s3) := (g2.trans h2).2
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
      · exact ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inl ⟨rfl, hbig⟩⟩
      · refine ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
        · have := congrArg (fun v : View => v.nodes.length) hv
          simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
          show id.val < s4.arena.nodes.val.length
          rw [hid]
          scalar_tac
        · obtain ⟨k1, hk1⟩ := htv
          obtain ⟨K2, hK2⟩ := hbm
          obtain ⟨K3, hK3⟩ := hom
          have hK : ∃ K, k1 ≤ K ∧ K2 ≤ K ∧ K3 ≤ K := ⟨max k1 (max K2 K3), by scalar_tac, by scalar_tac, by scalar_tac⟩
          obtain ⟨K, hK1, hK2', hK3'⟩ := hK
          have mt := meaning_le_gen hsub13 k1 K hK1 head.test tv hk1
          have mb := listMapM_le (fun a => meaning_le_gen hsub13 K2 K hK2' a) _ _ (hK2 K2 (Nat.le_refl _))
          have mo := listMapM_le (fun a => meaning_le_gen hsub13 K3 K hK3' a) _ _ (hK3 K3 (Nat.le_refl _))
          have el2 : (viewOf s2).lists = (viewOf s1).lists ++ head.body.val := by rw [e2]; simp [alloc.vec.Vec.deref]
          have el3 : (viewOf s3).lists = (viewOf s2).lists ++ orelse.val := by rw [e3]
          have sb : slice (viewOf s3).lists val.start.val val.len.val = some head.body.val := by
            have hdl : (alloc.vec.Vec.deref head.body).val.length = head.body.val.length := by
              simp [alloc.vec.Vec.deref]
            rw [st2, ln2, hdl, el3, el2]
            exact slice_le (List.prefix_append _ _) _ _ _ (slice_append (viewOf s1).lists head.body.val)
          have so : slice (viewOf s3).lists val1.start.val val1.len.val = some orelse.val := by
            rw [st3, ln3, el3]
            exact slice_append _ _
          have hnode : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
          have := while_means (viewOf s3) id head.test val val1 ⟨a, c⟩ tv bs os head.body.val orelse.val K hnode
            mt sb mb so mo
          rw [hv]
          have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val e.val := by
            rw [extra_eq_solidStop toks pos.val e.val he]
            have ht3 : s3.tokens.val = toks.val := by rw [h1.1]
            simp only [ht3] at ha hc
            simp only [specSpan, ha, hc]
          rw [hsp] at this
          exact this


theorem if_means (l : View) (id test : tree.NodeId) (bl ol : tree.NodeList) (range : text.TextRange)
    (tv : Spec.Node) (bs os : List Spec.Node) (bids oids : List tree.NodeId) (k : Nat)
    (hid : id.val = l.nodes.length) (ht : meaning l k test = some tv)
    (hsb : slice l.lists bl.start.val bl.len.val = some bids) (hb : bids.mapM (meaning l k) = some bs)
    (hso : slice l.lists ol.start.val ol.len.val = some oids) (ho : oids.mapM (meaning l k) = some os) :
    Means (l.push ⟨.Stmt (.If test bl ol), range⟩) id (.ifStmt tv bs os (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Stmt (.If test bl ol), range⟩
  have ht' : meaning ⟨l.nodes ++ [⟨.Stmt (.If test bl ol), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k test = some tv :=
    meaning_le hsub k test tv ht
  have hb' : bids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.If test bl ol), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some bs :=
    listMapM_le (fun a => meaning_le hsub k a) bids bs hb
  have ho' : oids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.If test bl ol), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some os :=
    listMapM_le (fun a => meaning_le hsub k a) oids os ho
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsb, hso, Option.bind_some, ht', hb', ho']
  rfl

theorem finish_if_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (head : compound.Branch) (orelse : Slice tree.NodeId) (pos e : Usize) (tv : Spec.Node)
    (bs os : List Spec.Node) (hg : Good toks s1)
    (he : e.val ≤ toks.val.length)
    (htv : Means (viewOf s1) head.test tv) (hbm : MeansAll (viewOf s1) head.body.val bs)
    (hom : MeansAll (viewOf s1) orelse.val os) :
    compound.finish_if s1 pos head orelse e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧
      s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.ifStmt tv bs os (Spec.extra (specToks toks) pos.val e.val))) ⦄ := by
  unfold compound.finish_if
  step with add_list_content toks s1 (alloc.vec.Vec.deref head.body) hg hr as ⟨r, s2, g1, g2, g3, g4, g5⟩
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
    obtain ⟨e2, st2, ln2⟩ := g5 val rfl
    step with add_list_content toks s2 orelse g1 hr as ⟨r1, s3, h1, h2, h3, h4, h5⟩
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
      obtain ⟨e3, st3, ln3⟩ := h5 val1 rfl
      step with finish_solid_range toks s3 (.Stmt (.If head.test val val1)) pos e h1 hr as
        ⟨r4, s4, f1, f2, f3, f4⟩
      have hsub13 : (viewOf s1).Sub (viewOf s3) := (g2.trans h2).2
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
      · exact ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inl ⟨rfl, hbig⟩⟩
      · refine ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
        · have := congrArg (fun v : View => v.nodes.length) hv
          simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
          show id.val < s4.arena.nodes.val.length
          rw [hid]
          scalar_tac
        · obtain ⟨k1, hk1⟩ := htv
          obtain ⟨K2, hK2⟩ := hbm
          obtain ⟨K3, hK3⟩ := hom
          have hK : ∃ K, k1 ≤ K ∧ K2 ≤ K ∧ K3 ≤ K := ⟨max k1 (max K2 K3), by scalar_tac, by scalar_tac, by scalar_tac⟩
          obtain ⟨K, hK1, hK2', hK3'⟩ := hK
          have mt := meaning_le_gen hsub13 k1 K hK1 head.test tv hk1
          have mb := listMapM_le (fun a => meaning_le_gen hsub13 K2 K hK2' a) _ _ (hK2 K2 (Nat.le_refl _))
          have mo := listMapM_le (fun a => meaning_le_gen hsub13 K3 K hK3' a) _ _ (hK3 K3 (Nat.le_refl _))
          have el2 : (viewOf s2).lists = (viewOf s1).lists ++ head.body.val := by rw [e2]; simp [alloc.vec.Vec.deref]
          have el3 : (viewOf s3).lists = (viewOf s2).lists ++ orelse.val := by rw [e3]
          have sb : slice (viewOf s3).lists val.start.val val.len.val = some head.body.val := by
            have hdl : (alloc.vec.Vec.deref head.body).val.length = head.body.val.length := by
              simp [alloc.vec.Vec.deref]
            rw [st2, ln2, hdl, el3, el2]
            exact slice_le (List.prefix_append _ _) _ _ _ (slice_append (viewOf s1).lists head.body.val)
          have so : slice (viewOf s3).lists val1.start.val val1.len.val = some orelse.val := by
            rw [st3, ln3, el3]
            exact slice_append _ _
          have hnode : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
          have := if_means (viewOf s3) id head.test val val1 ⟨a, c⟩ tv bs os head.body.val orelse.val K hnode
            mt sb mb so mo
          rw [hv]
          have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val e.val := by
            rw [extra_eq_solidStop toks pos.val e.val he]
            have ht3 : s3.tokens.val = toks.val := by rw [h1.1]
            simp only [ht3] at ha hc
            simp only [specSpan, ha, hc]
          rw [hsp] at this
          exact this

end seedbed_python.parser
