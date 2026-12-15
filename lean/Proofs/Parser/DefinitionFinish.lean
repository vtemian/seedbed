import Proofs.Parser.BranchFinish
import Proofs.Parser.PrimaryCalls
import Proofs.Parser.DefinitionTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ManyOk (l : View) (nl : tree.NodeList) (vs : List Spec.Node) : Prop :=
  ∃ ids, slice l.lists nl.start.val nl.len.val = some ids ∧ MeansAll l ids vs

theorem ManyOk.grow {l l' : View} {nl : tree.NodeList} {vs : List Spec.Node}
    (h : ManyOk l nl vs) (hp : l.Sub l') : ManyOk l' nl vs := by
  obtain ⟨ids, hs, hm⟩ := h
  exact ⟨ids, slice_le hp.2.1 _ _ _ hs, hm.grow hp⟩

theorem class_means (l : View) (id : tree.NodeId) (nm : text.TextRange) (range : text.TextRange)
    (bl kl bol dl tl : tree.NodeList) (bv kv bov dv tv : List Spec.Node)
    (hid : id.val = l.nodes.length) (h1 : ManyOk l bl bv) (h2 : ManyOk l kl kv)
    (h3 : ManyOk l bol bov) (h4 : ManyOk l dl dv) (h5 : ManyOk l tl tv) :
    Means (l.push ⟨.Stmt (.ClassDef nm bl kl bol dl tl), range⟩) id
      (.classDef (specSpan nm) bv kv bov dv tv (specSpan range)) := by
  obtain ⟨i1, s1, K1, hK1⟩ := h1
  obtain ⟨i2, s2, K2, hK2⟩ := h2
  obtain ⟨i3, s3, K3, hK3⟩ := h3
  obtain ⟨i4, s4, K4, hK4⟩ := h4
  obtain ⟨i5, s5, K5, hK5⟩ := h5
  have hsub := View.Sub.push l ⟨.Stmt (.ClassDef nm bl kl bol dl tl), range⟩
  have m1 : i1.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.ClassDef nm bl kl bol dl tl), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max K1 (max K2 (max K3 (max K4 K5))))) = some bv :=
    listMapM_le (fun a => meaning_le hsub _ a) i1 bv (hK1 _ (by scalar_tac))
  have m2 : i2.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.ClassDef nm bl kl bol dl tl), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max K1 (max K2 (max K3 (max K4 K5))))) = some kv :=
    listMapM_le (fun a => meaning_le hsub _ a) i2 kv (hK2 _ (by scalar_tac))
  have m3 : i3.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.ClassDef nm bl kl bol dl tl), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max K1 (max K2 (max K3 (max K4 K5))))) = some bov :=
    listMapM_le (fun a => meaning_le hsub _ a) i3 bov (hK3 _ (by scalar_tac))
  have m4 : i4.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.ClassDef nm bl kl bol dl tl), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max K1 (max K2 (max K3 (max K4 K5))))) = some dv :=
    listMapM_le (fun a => meaning_le hsub _ a) i4 dv (hK4 _ (by scalar_tac))
  have m5 : i5.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.ClassDef nm bl kl bol dl tl), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max K1 (max K2 (max K3 (max K4 K5))))) = some tv :=
    listMapM_le (fun a => meaning_le hsub _ a) i5 tv (hK5 _ (by scalar_tac))
  refine ⟨max K1 (max K2 (max K3 (max K4 K5))) + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, s1, s2, s3, s4, s5, Option.bind_some, m1, m2, m3, m4, m5]
  rfl

def addOne (items : Slice tree.NodeId)
    (fin : tree.NodeList → Parser →
      Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser))
    (s : Parser) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r, s1) ← action.add_list s items
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => fin val s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem addOne_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (items : Slice tree.NodeId)
    (vs : List Spec.Node)
    (fin : tree.NodeList → Parser →
      Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser))
    (P : core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Parser → Prop)
    (hg : Good toks s) (hr : Room toks) (hm : MeansAll (viewOf s) items.val vs)
    (hfin : ∀ nl s', Good toks s' → Grow s s' → s'.memo = s.memo → ManyOk (viewOf s') nl vs →
      fin nl s' ⦃ r s'' => P r s'' ⦄)
    (hbig : ∀ s', Good toks s' → Grow s s' → s'.memo = s.memo → (viewOf s').Big → P (.Err .TooLarge) s') :
    addOne items fin s ⦃ r s' => P r s' ⦄ := by
  unfold addOne
  step with add_list_content toks s items hg hr as ⟨r3, s3, d1, d2, dm, de, dc⟩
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
      obtain ⟨rfl, hbig'⟩ := de _ rfl
      exact hbig _ d1 d2 dm hbig'
  | Continue nl =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨hv3, hs3, hl3⟩ := dc nl rfl
    refine hfin nl s3 d1 d2 dm ⟨items.val, ?_, hm.grow d2.2⟩
    rw [hv3, hs3, hl3]
    exact slice_append _ _

theorem finish_class_eq (s : Parser) (parts : definition.ClassParts) (decorators : Slice tree.NodeId)
    (pos e : Usize) :
    definition.finish_class s parts decorators (pos, e) =
      addOne (alloc.vec.Vec.deref parts.bases) (fun nl1 s1 =>
      addOne (alloc.vec.Vec.deref parts.keywords) (fun nl2 s2 =>
      addOne (alloc.vec.Vec.deref parts.body) (fun nl3 s3 =>
      addOne decorators (fun nl4 s4 =>
      addOne (alloc.vec.Vec.deref parts.type_params) (fun nl5 s5 =>
        action.finish_solid s5 (tree.NodeKind.Stmt (tree.Stmt.ClassDef parts.name nl1 nl2 nl3 nl4 nl5)) pos e)
        s4) s3) s2) s1) s := by
  unfold definition.finish_class addOne
  rfl

theorem class_final_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s5 : Parser)
    (nm : text.TextRange) (nl1 nl2 nl3 nl4 nl5 : tree.NodeList) (pos e : Usize)
    (bv kv bov dv tv : List Spec.Node) (hg : Good toks s5) (he : e.val ≤ toks.val.length)
    (m1 : ManyOk (viewOf s5) nl1 bv) (m2 : ManyOk (viewOf s5) nl2 kv) (m3 : ManyOk (viewOf s5) nl3 bov)
    (m4 : ManyOk (viewOf s5) nl4 dv) (m5 : ManyOk (viewOf s5) nl5 tv) :
    action.finish_solid s5 (tree.NodeKind.Stmt (tree.Stmt.ClassDef nm nl1 nl2 nl3 nl4 nl5)) pos e ⦃ r s' =>
      Good toks s' ∧ Grow s5 s' ∧ s'.memo = s5.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.classDef (specSpan nm) bv kv bov dv tv
          (Spec.extra (specToks toks) pos.val e.val))) ⦄ := by
  step with finish_solid_range toks s5 (.Stmt (.ClassDef nm nl1 nl2 nl3 nl4 nl5)) pos e hg hr as
    ⟨r4, s4, f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
  · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hbig⟩⟩
  · refine ⟨f1, f2, f3, Or.inr ⟨id, rfl, ?_, ?_⟩⟩
    · have := congrArg (fun v : View => v.nodes.length) hv
      simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
      show id.val < s4.arena.nodes.val.length
      rw [hid]
      scalar_tac
    · have hnode : id.val = (viewOf s5).nodes.length := by simpa [viewOf, treeView] using hid
      have := class_means (viewOf s5) id nm ⟨a, c⟩ nl1 nl2 nl3 nl4 nl5 bv kv bov dv tv hnode m1 m2 m3 m4 m5
      rw [hv]
      have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val e.val := by
        rw [extra_eq_solidStop toks pos.val e.val he]
        have ht3 : s5.tokens.val = toks.val := by rw [hg.1]
        simp only [ht3] at ha hc
        simp only [specSpan, ha, hc]
      rw [hsp] at this
      exact this

theorem finish_class_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (parts : definition.ClassParts) (decorators : Slice tree.NodeId) (pos e : Usize)
    (bv kv bov dv tv : List Spec.Node) (hg : Good toks s1) (he : e.val ≤ toks.val.length)
    (hb : MeansAll (viewOf s1) parts.bases.val bv) (hk : MeansAll (viewOf s1) parts.keywords.val kv)
    (hbody : MeansAll (viewOf s1) parts.body.val bov) (hd : MeansAll (viewOf s1) decorators.val dv)
    (ht : MeansAll (viewOf s1) parts.type_params.val tv) :
    definition.finish_class s1 parts decorators (pos, e) ⦃ r s' =>
      Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.classDef (specSpan parts.name) bv kv bov dv tv
          (Spec.extra (specToks toks) pos.val e.val))) ⦄ := by
  rw [finish_class_eq]
  refine addOne_spec toks s1 _ bv _ _ hg hr (by simpa [alloc.vec.Vec.deref] using hb)
    (fun nl1 s2 g2 gr2 gm2 mo1 => ?_) (fun s' g gr gm hbg => ⟨g, gr, gm, Or.inl ⟨rfl, hbg⟩⟩)
  refine addOne_spec toks s2 _ kv _ _ g2 hr
    (by simpa [alloc.vec.Vec.deref] using hk.grow gr2.2) (fun nl2 s3 g3 gr3 gm3 mo2 => ?_)
    (fun s' g gr gm hbg => ⟨g, gr2.trans gr, by rw [gm, gm2], Or.inl ⟨rfl, hbg⟩⟩)
  refine addOne_spec toks s3 _ bov _ _ g3 hr
    (by simpa [alloc.vec.Vec.deref] using hbody.grow (gr2.trans gr3).2)
    (fun nl3 s4 g4 gr4 gm4 mo3 => ?_)
    (fun s' g gr gm hbg => ⟨g, gr2.trans (gr3.trans gr), by rw [gm, gm3, gm2], Or.inl ⟨rfl, hbg⟩⟩)
  refine addOne_spec toks s4 _ dv _ _ g4 hr (hd.grow (gr2.trans (gr3.trans gr4)).2)
    (fun nl4 s5 g5 gr5 gm5 mo4 => ?_)
    (fun s' g gr gm hbg => ⟨g, gr2.trans (gr3.trans (gr4.trans gr)), by rw [gm, gm4, gm3, gm2],
      Or.inl ⟨rfl, hbg⟩⟩)
  refine addOne_spec toks s5 _ tv _ _ g5 hr
    (by simpa [alloc.vec.Vec.deref] using ht.grow (gr2.trans (gr3.trans (gr4.trans gr5))).2)
    (fun nl5 s6 g6 gr6 gm6 mo5 => ?_)
    (fun s' g gr gm hbg => ⟨g, gr2.trans (gr3.trans (gr4.trans (gr5.trans gr))),
      by rw [gm, gm5, gm4, gm3, gm2], Or.inl ⟨rfl, hbg⟩⟩)
  have hgr2 : Grow s2 s6 := gr3.trans (gr4.trans (gr5.trans gr6))
  have hgr3 : Grow s3 s6 := gr4.trans (gr5.trans gr6)
  have hgr4 : Grow s4 s6 := gr5.trans gr6
  refine WP.spec_mono (class_final_spec toks hr s6 parts.name nl1 nl2 nl3 nl4 nl5 pos e bv kv bov dv tv
    g6 he (mo1.grow hgr2.2) (mo2.grow hgr3.2) (mo3.grow hgr4.2) (mo4.grow gr6.2) mo5) ?_
  rintro ⟨r, s'⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, gr2.trans (gr3.trans (gr4.trans (gr5.trans (gr6.trans h2)))),
    by rw [h3, gm6, gm5, gm4, gm3, gm2], h4⟩

end seedbed_python.parser
