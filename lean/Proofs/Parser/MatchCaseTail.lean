import Proofs.Parser.MatchCaseBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def caseTailM (source : Slice U8) (state2 : Parser) (val pos : Usize) (pat : tree.NodeId)
    (guard : Option tree.NodeId) (after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b1 ← parser.«at» state2 after token.TokenKind.Colon
  if b1
  then
    let i1 ← after + 1#usize
    let (r3, state3) ← compound.parse_block source state2 i1 val
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      match val3 with
      | none => do
        let r4 ← no_match tree.NodeId
        ok (r4, state3)
      | some body => do
        let s1 := alloc.vec.Vec.deref body.value
        let (r4, state4) ← action.add_list state3 s1
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          action.finish_solid state4
            (tree.NodeKind.MatchCase { pattern := pat, guard := guard, body := val4 }) pos body.«end»
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r5 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
          ok (r5, state4)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r4, state3)
  else do
    let r3 ← no_match tree.NodeId
    ok (r3, state2)

theorem case_tail (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (pos after : Usize) (hpe : pos.val < after.val) (hfit : SeedsFit .case_block seeds pos.val)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (pat : tree.NodeId) (gd : Option tree.NodeId) (pv : Spec.Node) (gv : Option Spec.Node)
    (acc : List (Spec.PTree Spec.Value))
    (hact : ∀ q a bs, (Spec.grammar st).action (specSrc src) (specToks toks) .case_block pos.val q
      (.alt 0 (.seq (acc ++ [.tok a, .val (.nodes bs)]))) =
        .node (.matchCase pv gv bs (Spec.extra (specToks toks) pos.val q)))
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hpm : Means (viewOf s) pat pv) (hgm : OMeans (viewOf s) gd gv) :
    caseTailM src s x pos pat gd after ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Colon, .ref .block] acc after.val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .case_block pos.val nodes (.alt 0 t) hit)
        s r s' ⦄ := by
  have ht := hg.1
  unfold caseTailM
  step with at_kind_spec s after .Colon
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
  split
  · rename_i hbt
    obtain ⟨hlt1, hkk1⟩ := hb1.mp hbt
    have hkC := kindAt_of_at toks s after.val .Colon ht hlt1 hkk1
    have hnext := next_lt_at he ht hlt1 hkk1 (by simp)
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = after.val + 1 := hi1
    step with hB seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg (by scalar_tac) hml hm hms
      as ⟨r3, s3, h3⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h3
    rw [hi1'] at g6
    step as ⟨cf3, hcf3⟩
    cases cf3 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf3
        subst hcf3
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial,
          lift_tok st _ _ _ _ _ _ _ hkC (exit_ref st _ _ _ _ _ _
            (agree_err_runL st _ _ .block _ _ _ hf _ (Q := fun _ _ => True) e g6) (by simp [resErr]))⟩
    | Continue val3 =>
      simp only [unbranch] at hcf3
      subst hcf3
      cases val3 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          lift_tok st _ _ _ _ _ _ _ hkC (exit_ref st _ _ _ _ _ _ (agree_none_runL st _ _ .block _ _ _ (Q := fun _ _ => True) g6)
            (by simp))⟩
      | some body =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33, h34⟩ := g3
        step with add_list_content toks s3 (alloc.vec.Vec.deref body.value) g1 hr
          as ⟨r4, s4, a1, a2, a3, a4, a5⟩
        step as ⟨cf4, hcf4⟩
        cases cf4 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e' =>
            simp only [unbranch] at hcf4
            subst hcf4
            step*
            obtain ⟨he', hbig⟩ := a4 e' rfl
            subst he'
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            exact ⟨a1, g2.trans a2, trivial, trivial, trivial, hbig⟩
        | Continue val4 =>
          simp only [unbranch] at hcf4
          subst hcf4
          simp only []
          obtain ⟨e4, st4, ln4⟩ := a5 val4 rfl
          step with finish_solid_range toks s4 (.MatchCase ⟨pat, gd, val4⟩) pos body.«end» a1 hr
            as ⟨r5, s5, f1, f2, f3, f4⟩
          have hsub34 : (viewOf s3).Sub (viewOf s4) := a2.2
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
          · exact ⟨f1, g2.trans (a2.trans f2), trivial, trivial, trivial, hbig⟩
          · have hmem : s5.memo = s3.memo := by rw [f3, a3]
            have hgrow : Grow s s5 := g2.trans (a2.trans f2)
            have hid' : id.val < s5.arena.nodes.val.length := by
              have := congrArg (fun v : View => v.nodes.length) hv
              simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
              rw [hid]
              scalar_tac
            refine ⟨f1, hgrow, ⟨by scalar_tac, h32, hid'⟩, g4,
              ⟨by rw [hmem]; exact MemoCorrect.grow g5 (a2.trans f2).2, by rw [hmem]; exact g7⟩,
              .seq (acc ++ [.tok after.val, .val (.nodes vs)]), ?_, ?_⟩
            · refine lift_tok_ev st _ _ _ _ _ _ hkC (ev_ref_ok st _ _ .block _ _ _ _ _ (ev_run hsa)
                (eventually_const (fun n => by simp [SQ_nil])))
            · refine ⟨_, hact _ _ _, ?_⟩
              obtain ⟨k1, hk1⟩ := hpm
              have hsub : (viewOf s).Sub (viewOf s4) := (g2.trans a2).2
              obtain ⟨K2, hK2⟩ := hgm.mapM hsub
              obtain ⟨K3, hK3⟩ := hmv
              obtain ⟨K, hl1, hl2, hl3⟩ : ∃ K, k1 ≤ K ∧ K2 ≤ K ∧ K3 ≤ K :=
                ⟨max k1 (max K2 K3), by scalar_tac, by scalar_tac, by scalar_tac⟩
              have mp := meaning_le_gen hsub k1 K hl1 pat pv hk1
              have mg := hK2 K hl2
              have mb := listMapM_le (fun a => meaning_le_gen hsub34 K3 K hl3 a) _ _ (hK3 K3 (Nat.le_refl _))
              have el4 : (viewOf s4).lists = (viewOf s3).lists ++ body.value.val := by
                rw [e4]; simp [alloc.vec.Vec.deref]
              have hdl : (alloc.vec.Vec.deref body.value).val.length = body.value.val.length := by
                simp [alloc.vec.Vec.deref]
              have sb : slice (viewOf s4).lists val4.start.val val4.len.val = some body.value.val := by
                rw [st4, ln4, hdl, el4]
                exact slice_append _ _
              have hnode : id.val = (viewOf s4).nodes.length := by simpa [viewOf, treeView] using hid
              have := match_case_means (viewOf s4) id pat gd val4 ⟨a, c⟩ pv gv vs body.value.val K hnode
                mp mg sb mb
              rw [hv]
              have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val body.«end».val := by
                rw [extra_eq_solidStop toks pos.val body.«end».val h32]
                have ht3 : s4.tokens.val = toks.val := by rw [a1.1]
                simp only [ht3] at ha hc
                simp only [specSpan, ha, hc]
              rw [hsp] at this
              exact this
  · rename_i hbf
    have hkC := kindAt_of_not_at toks s after.val .Colon ht (fun h => hbf (hb1.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ev_tok_no st _ _ _ _ _ _ hkC⟩

end seedbed_python.parser
