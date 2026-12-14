import Proofs.Parser.ForStmtBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def forNode : compound.Flavor → Spec.Node → Spec.Node → List Spec.Node → List Spec.Node → Spec.Span →
    Spec.Node
  | .Plain, t, i, b, o, sp => .forStmt t i b o sp
  | .Async, t, i, b, o, sp => .asyncForStmt t i b o sp

def forStmtOf : compound.Flavor → tree.NodeId → tree.NodeId → tree.NodeList → tree.NodeList → tree.Stmt
  | .Plain, t, i, b, o => .For t i b o none
  | .Async, t, i, b, o => .AsyncFor t i b o none

theorem for_means (fl : compound.Flavor) (l : View) (id tgt it : tree.NodeId) (bl ol : tree.NodeList)
    (range : text.TextRange) (tv iv : Spec.Node) (bs os : List Spec.Node) (bids oids : List tree.NodeId)
    (k : Nat) (hid : id.val = l.nodes.length) (ht : meaning l k tgt = some tv) (hi : meaning l k it = some iv)
    (hsb : slice l.lists bl.start.val bl.len.val = some bids) (hb : bids.mapM (meaning l k) = some bs)
    (hso : slice l.lists ol.start.val ol.len.val = some oids) (ho : oids.mapM (meaning l k) = some os) :
    Means (l.push ⟨.Stmt (forStmtOf fl tgt it bl ol), range⟩) id (forNode fl tv iv bs os (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Stmt (forStmtOf fl tgt it bl ol), range⟩
  have ht' := meaning_le hsub k tgt tv ht
  have hi' := meaning_le hsub k it iv hi
  have hb' := listMapM_le (fun a => meaning_le hsub k a) bids bs hb
  have ho' := listMapM_le (fun a => meaning_le hsub k a) oids os ho
  cases fl <;>
  · simp only [View.push, forStmtOf] at ht' hi' hb' ho'
    rw [meaning]
    simp only [forStmtOf, forNode, View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, hsb, hso, Option.bind_some, ht', hi', hb', ho']
    rfl

theorem finish_for_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (parts : compound.ForParts) (orelse : Slice tree.NodeId) (pos e : Usize) (tv iv : Spec.Node)
    (bs os : List Spec.Node) (hg : Good toks s1)
    (he : e.val ≤ toks.val.length)
    (htv : Means (viewOf s1) parts.target tv) (hiv : Means (viewOf s1) parts.iter iv)
    (hbm : MeansAll (viewOf s1) parts.body.val bs) (hom : MeansAll (viewOf s1) orelse.val os) :
    compound.finish_for s1 pos parts orelse e ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧
      s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (forNode parts.flavor tv iv bs os (Spec.extra (specToks toks) pos.val e.val))) ⦄ := by
  unfold compound.finish_for
  step with add_list_content toks s1 (alloc.vec.Vec.deref parts.body) hg hr as ⟨r, s2, g1, g2, g3, g4, g5⟩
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
      generalize parts.flavor = fl at *
      cases fl <;>
      · simp only [bind_ok]
        step with finish_solid_range toks s3 _ pos e h1 hr as ⟨r4, s4, f1, f2, f3, f4⟩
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
            obtain ⟨k0, hk0⟩ := hiv
            obtain ⟨K2, hK2⟩ := hbm
            obtain ⟨K3, hK3⟩ := hom
            obtain ⟨K, hK1, hK0, hK2', hK3'⟩ : ∃ K, k1 ≤ K ∧ k0 ≤ K ∧ K2 ≤ K ∧ K3 ≤ K :=
              ⟨max k1 (max k0 (max K2 K3)), by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
            have mt := meaning_le_gen hsub13 k1 K hK1 parts.target tv hk1
            have mi := meaning_le_gen hsub13 k0 K hK0 parts.iter iv hk0
            have mb := listMapM_le (fun a => meaning_le_gen hsub13 K2 K hK2' a) _ _ (hK2 K2 (Nat.le_refl _))
            have mo := listMapM_le (fun a => meaning_le_gen hsub13 K3 K hK3' a) _ _ (hK3 K3 (Nat.le_refl _))
            have el2 : (viewOf s2).lists = (viewOf s1).lists ++ parts.body.val := by rw [e2]; simp [alloc.vec.Vec.deref]
            have el3 : (viewOf s3).lists = (viewOf s2).lists ++ orelse.val := by rw [e3]
            have sb : slice (viewOf s3).lists val.start.val val.len.val = some parts.body.val := by
              have hdl : (alloc.vec.Vec.deref parts.body).val.length = parts.body.val.length := by
                simp [alloc.vec.Vec.deref]
              rw [st2, ln2, hdl, el3, el2]
              exact slice_le (List.prefix_append _ _) _ _ _ (slice_append (viewOf s1).lists parts.body.val)
            have so : slice (viewOf s3).lists val1.start.val val1.len.val = some orelse.val := by
              rw [st3, ln3, el3]
              exact slice_append _ _
            have hnode : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
            rw [hv]
            have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val e.val := by
              rw [extra_eq_solidStop toks pos.val e.val he]
              have ht3 : s3.tokens.val = toks.val := by rw [h1.1]
              simp only [ht3] at ha hc
              simp only [specSpan, ha, hc]
            rw [← hsp]
            first
              | exact for_means .Plain (viewOf s3) id parts.target parts.iter val val1 ⟨a, c⟩ tv iv bs os
                  parts.body.val orelse.val K hnode mt mi sb mb so mo
              | exact for_means .Async (viewOf s3) id parts.target parts.iter val val1 ⟨a, c⟩ tv iv bs os
                  parts.body.val orelse.val K hnode mt mi sb mb so mo

end seedbed_python.parser
