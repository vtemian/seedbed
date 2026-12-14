import Proofs.Parser.KvRules
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem dict_means (l : View) (id : tree.NodeId) (kl : tree.OptionalNodeList) (vl : tree.NodeList)
    (range : text.TextRange) (ks : List (Option tree.NodeId)) (vs : List tree.NodeId)
    (kn : List (Option Spec.Node)) (vn : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hsk : slice l.olists kl.start.val kl.len.val = some ks)
    (hsv : slice l.lists vl.start.val vl.len.val = some vs)
    (hmk : ks.mapM (fun o => o.mapM (meaning l k)) = some kn) (hmv : vs.mapM (meaning l k) = some vn) :
    Means (l.push ⟨.Expr (.Dict kl vl), range⟩) id (.dict kn vn (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Expr (.Dict kl vl), range⟩
  have hmk' : ks.mapM (fun o => o.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Dict kl vl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k))
      = some kn :=
    listMapM_le (fun o => optionMapM_le (fun a => meaning_le hsub k a) o) ks kn hmk
  have hmv' : vs.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Dict kl vl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vn :=
    listMapM_le (fun a => meaning_le hsub k a) vs vn hmv
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsk, hsv, Option.bind_some, hmk', hmv']
  rfl

def dictTail (state1 : Parser) (keys : alloc.vec.Vec (Option tree.NodeId)) (values : alloc.vec.Vec tree.NodeId)
    (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref keys
  let (r2, state2) ← action.add_optional_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 => do
    let s1 := alloc.vec.Vec.deref values
    let (r3, state3) ← action.add_list state2 s1
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val3 => do
      let i1 ← after + 1#usize
      action.finish state3 (tree.NodeKind.Expr (tree.Expr.Dict val2 val3)) pos i1
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r4, state3)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

theorem dict_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (keys : alloc.vec.Vec (Option tree.NodeId)) (values : alloc.vec.Vec tree.NodeId) (pos after : Usize)
    (hg : Good toks s1) (hle : pos.val ≤ after.val) (hlt : after.val < toks.val.length)
    (kn : List (Option Spec.Node)) (vn : List Spec.Node)
    (hmk : MeansOAll (viewOf s1) keys.val kn) (hmv : MeansAll (viewOf s1) values.val vn) :
    dictTail s1 keys values pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = after.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.dict kn vn (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
          (toks.val[after.val]).range.«end»⟩))) ⦄ := by
  unfold dictTail
  step with add_optional_list_content toks s1 (alloc.vec.Vec.deref keys) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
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
    step with add_list_content toks s2 (alloc.vec.Vec.deref values) g1 hr as ⟨r3, s3, h1, h2, h3, h4, h5⟩
    step as ⟨cf3, hcf3⟩
    cases cf3 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf3
        subst hcf3
        step*
        obtain ⟨he, hbig⟩ := h4 e rfl
        subst he
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨h1, g2.trans h2, by rw [h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
    | Continue val3 =>
      simp only [unbranch] at hcf3
      subst hcf3
      simp only []
      obtain ⟨e3, st3, ln3⟩ := h5 val3 rfl
      step as ⟨i, hi⟩
      step with finish_range toks s3 (.Expr (.Dict val2 val3)) pos i h1 hr (by scalar_tac) (by scalar_tac)
        as ⟨r4, s4, f1, f2, f3, f4⟩
      have hgrow : (viewOf s1).Sub (viewOf s3) := (g2.trans h2).2
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
      · exact ⟨f1, (g2.trans h2).trans f2, by rw [f3, h3, g3], Or.inl ⟨rfl, hlen⟩⟩
      · refine ⟨f1, (g2.trans h2).trans f2, by rw [f3, h3, g3], Or.inr ⟨id, i, rfl, by scalar_tac, ?_, ?_⟩⟩
        · rw [viewOf_nodes hv]
          simp [hid]
        · rw [hv]
          obtain ⟨K1, hK1⟩ := hmk.grow hgrow
          obtain ⟨K2, hK2⟩ := hmv.grow hgrow
          have hp1 : i.val - 1 = after.val := by scalar_tac
          simp only [hp1]
          refine dict_means (viewOf s3) id val2 val3 _ keys.val values.val kn vn (max K1 K2)
            (by simpa [viewOf, treeView] using hid) ?_ ?_ (hK1 _ (Nat.le_max_left _ _))
            (hK2 _ (Nat.le_max_right _ _))
          · rw [e3, e2]
            simp only [st2, ln2, vec_deref_length]
            have := slice_append (viewOf s1).olists keys.val
            simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this
          · rw [e3, e2]
            simp only [st3, ln3, vec_deref_length]
            have := slice_append (viewOf s1).lists values.val
            simpa [e2, e3, st3, ln3, alloc.vec.Vec.deref] using this

end seedbed_python.parser
