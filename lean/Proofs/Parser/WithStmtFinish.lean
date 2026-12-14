import Proofs.Parser.WithStmtClauses
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def withStmtOf : compound.Flavor → tree.NodeList → tree.NodeList → tree.Stmt
  | .Plain, i, b => .With i b none
  | .Async, i, b => .AsyncWith i b none

theorem with_means (fl : compound.Flavor) (l : View) (id : tree.NodeId) (il bl : tree.NodeList)
    (range : text.TextRange) (is bs : List Spec.Node) (iids bids : List tree.NodeId) (k : Nat)
    (hid : id.val = l.nodes.length)
    (hsi : slice l.lists il.start.val il.len.val = some iids) (hi : iids.mapM (meaning l k) = some is)
    (hsb : slice l.lists bl.start.val bl.len.val = some bids) (hb : bids.mapM (meaning l k) = some bs) :
    Means (l.push ⟨.Stmt (withStmtOf fl il bl), range⟩) id (wnode fl is bs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Stmt (withStmtOf fl il bl), range⟩
  have hi' := listMapM_le (fun a => meaning_le hsub k a) iids is hi
  have hb' := listMapM_le (fun a => meaning_le hsub k a) bids bs hb
  cases fl <;>
  · simp only [View.push, withStmtOf] at hi' hb'
    rw [meaning]
    simp only [withStmtOf, wnode, View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, hsi, hsb, Option.bind_some, hi', hb']
    rfl

def finishWithM (fl : compound.Flavor) (state1 : Parser) (pos : Usize)
    (clauses : Hit compound.WithClauses) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref clauses.value.items
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let s1 := alloc.vec.Vec.deref clauses.value.body
    let (r3, state3) ← action.add_list state2 s1
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let s2 ←
        match fl with
        | compound.Flavor.Plain => ok (tree.Stmt.With val2 val3 none)
        | compound.Flavor.Async => ok (tree.Stmt.AsyncWith val2 val3 none)
      action.finish_solid state3 (tree.NodeKind.Stmt s2) pos clauses.«end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r4, state3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

theorem finish_with_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (clauses : Hit compound.WithClauses) (fl : compound.Flavor) (pos : Usize) (is bs : List Spec.Node)
    (hg : Good toks s1) (he : clauses.«end».val ≤ toks.val.length)
    (hmi : MeansAll (viewOf s1) clauses.value.items.val is)
    (hmb : MeansAll (viewOf s1) clauses.value.body.val bs) :
    finishWithM fl s1 pos clauses ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, clauses.«end»⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (wnode fl is bs (Spec.extra (specToks toks) pos.val clauses.«end».val))) ⦄ := by
  unfold finishWithM
  step with add_list_content toks s1 (alloc.vec.Vec.deref clauses.value.items) hg hr as ⟨r, s2, g1, g2, g3, g4, g5⟩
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
    step with add_list_content toks s2 (alloc.vec.Vec.deref clauses.value.body) g1 hr
      as ⟨r1, s3, h1, h2, h3, h4, h5⟩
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
      generalize fl = fl' at *
      cases fl' <;>
      · simp only [bind_ok]
        step with finish_solid_range toks s3 _ pos clauses.«end» h1 hr as ⟨r4, s4, f1, f2, f3, f4⟩
        have hsub13 : (viewOf s1).Sub (viewOf s3) := (g2.trans h2).2
        rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
        · exact ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inl ⟨rfl, hbig⟩⟩
        · refine ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
          · have := congrArg (fun v : View => v.nodes.length) hv
            simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
            show id.val < s4.arena.nodes.val.length
            rw [hid]
            scalar_tac
          · obtain ⟨K2, hK2⟩ := hmi
            obtain ⟨K3, hK3⟩ := hmb
            obtain ⟨K, hK2', hK3'⟩ : ∃ K, K2 ≤ K ∧ K3 ≤ K := ⟨max K2 K3, by scalar_tac, by scalar_tac⟩
            have mi := listMapM_le (fun a => meaning_le_gen hsub13 K2 K hK2' a) _ _ (hK2 K2 (Nat.le_refl _))
            have mb := listMapM_le (fun a => meaning_le_gen hsub13 K3 K hK3' a) _ _ (hK3 K3 (Nat.le_refl _))
            have el2 : (viewOf s2).lists = (viewOf s1).lists ++ clauses.value.items.val := by
              rw [e2]; simp [alloc.vec.Vec.deref]
            have el3 : (viewOf s3).lists = (viewOf s2).lists ++ clauses.value.body.val := by rw [e3]; simp [alloc.vec.Vec.deref]
            have sb : slice (viewOf s3).lists val1.start.val val1.len.val = some clauses.value.body.val := by
              rw [st3, ln3, el3]
              have hdl : (alloc.vec.Vec.deref clauses.value.body).val.length = clauses.value.body.val.length := by
                simp [alloc.vec.Vec.deref]
              rw [hdl]
              exact slice_append _ _
            have si : slice (viewOf s3).lists val.start.val val.len.val = some clauses.value.items.val := by
              have hdl : (alloc.vec.Vec.deref clauses.value.items).val.length = clauses.value.items.val.length := by
                simp [alloc.vec.Vec.deref]
              rw [st2, ln2, hdl, el3, el2]
              exact slice_le (List.prefix_append _ _) _ _ _ (slice_append (viewOf s1).lists clauses.value.items.val)
            have hnode : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
            rw [hv]
            have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val clauses.«end».val := by
              rw [extra_eq_solidStop toks pos.val clauses.«end».val he]
              have ht3 : s3.tokens.val = toks.val := by rw [h1.1]
              simp only [ht3] at ha hc
              simp only [specSpan, ha, hc]
            rw [← hsp]
            first
              | exact with_means .Plain (viewOf s3) id val val1 ⟨a, c⟩ _ _ _ _ K hnode si mi sb mb
              | exact with_means .Async (viewOf s3) id val val1 ⟨a, c⟩ _ _ _ _ K hnode si mi sb mb

end seedbed_python.parser
