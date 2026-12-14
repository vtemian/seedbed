import Proofs.Parser.FstringFullLoop
import Proofs.Parser.FstringEnclosingEq
import Proofs.Parser.StringFold
import Proofs.Parser.FstringBuild
import Proofs.Parser.TstringPieces
import Proofs.Parser.StringConcat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fullAlt : Spec.Peg Spec.Rule := .seq [.tok .Colon, .star (.ref .fstring_format_spec)]

def FullQ (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop :=
  fun nodes t hit => ActQ st (specSrc src) (specToks toks) .fstring_full_format_spec pos.val nodes (.alt 0 t) hit

theorem altpost_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (s s' : Parser) (e : error.ParseError)
    (h1 : Good toks s') (h2 : Grow s s') (htl : e = .TooLarge) (hbig : (viewOf s').Big) :
    AltPost st toks src seeds pos F f Q s (.Err e) s' := by
  subst htl
  exact ⟨h1, h2, trivial, trivial, trivial, hbig⟩

theorem break_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (s s1 : Parser)
    {β : Type} (r : core.result.Result β error.ParseError)
    (h1 : Good toks s1) (h2 : Grow s s1)
    (h3 : ∀ e, r = .Err e → e = .TooLarge ∧ (viewOf s1).Big)
    (res : core.result.Result Never error.ParseError)
    (hcf : r = unbranch (core.ops.control_flow.ControlFlow.Break res)) :
    (do
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) res
      ok (r1, s1)) ⦃ r1 s' => AltPost st toks src seeds pos F f Q s r1 s' ⦄ := by
  cases res with
  | Ok x => exact nomatch x
  | Err e0 =>
    have e1 : r = .Err e0 := by simpa [unbranch] using hcf
    step as ⟨r3, hr3⟩
    simp only [resErr] at hr3
    simp only [hr3]
    obtain ⟨a, b⟩ := h3 e0 e1
    exact altpost_err st toks src seeds pos F f Q s s1 e0 h1 h2 a b

theorem AltPost.lift {st : Spec.Stubs} {toks : alloc.vec.Vec token.Token} {src : Slice U8} {seeds : Seeds}
    {pos : Usize} {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {s s1 s' : Parser}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : Grow s s1) (a : AltPost st toks src seeds pos F f Q s1 r s') : AltPost st toks src seeds pos F f Q s r s' := by
  obtain ⟨a1, a2, a3⟩ := a
  exact ⟨a1, h.trans a2, a3⟩

def fullTail (source : Slice U8) (state1 : Parser) (pos : Usize) (val1 : Sequence) :
    Result ((core.result.Result (Option (Hit tree.NodeId)) error.ParseError) × Parser) := do
  let raw ← string.enclosing_raw source state1 pos
  let s := alloc.vec.Vec.deref val1.items
  let i1 ← string.text_pieces source state1 s raw
  if i1 >= 2#usize
  then
    let range ← action.node_range state1 pos val1.«end»
    let (r2, state2) ← action.add_literal state1 { range, kind := tree.LiteralKind.Str } none
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let r3 ← matched val2 val1.«end»
      ok (r3, state2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r3, state2)
  else
    let s1 := alloc.vec.Vec.deref val1.items
    let (r2, state2) ← string.joined_values source state1 s1 raw
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let s2 := alloc.vec.Vec.deref val2
      let items ← string.nodes_items state2 (alloc.vec.Vec.new string.Item) s2
      let s3 := alloc.vec.Vec.deref items
      let (r3, state3) ← string.fold_items state2 s3
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let s4 := alloc.vec.Vec.deref val3
        let (r4, state4) ← action.add_list state3 s4
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          action.finish state4 (tree.NodeKind.Expr (tree.Expr.JoinedStr val4)) pos val1.«end»
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
          ok (r5, state4)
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

theorem full_tail_spec (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (pos : Usize) (f : Nat) (s1 : Parser) (q : Sequence)
    (L : List (Spec.PTree Spec.Value)) (hg : Good toks s1) (hp : pos.val < toks.val.length)
    (hk : (toks.val[pos.val]'hp).kind = .Colon)
    (hqe : q.«end».val ≤ toks.val.length) (hqp : pos.val + 1 ≤ q.«end».val)
    (hsol : q.«end».val = pos.val + 1 ∨ SolidEnd toks q.«end».val)
    (hmeans : MeansAll (viewOf s1) q.items.val (Spec.nodesOf L))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n fullAlt)
      (.ok (.seq [.tok pos.val, .list L]) q.«end».val))
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) :
    fullTail src s1 pos q ⦃ r s' => AltPost st toks src seeds pos
      (fun n => cx st (specSrc src) (specToks toks) pos.val n fullAlt) f (FullQ st src toks pos) s1 r s' ⦄ := by
  unfold fullTail
  step with enclosing_raw_eq toks src s1 hg.1 pos as ⟨raw, hraw⟩
  have hdv : (alloc.vec.Vec.deref q.items).val = q.items.val := by simp [alloc.vec.Vec.deref]
  have hsolf : pos.val < q.«end».val → ∃ h : q.«end».val - 1 < toks.val.length,
      Spec.isLayoutKind (toks.val[q.«end».val - 1]).kind = false := by
    intro hlt
    rcases hsol with h | h
    · have hh : q.«end».val - 1 = pos.val := by scalar_tac
      refine ⟨by scalar_tac, ?_⟩
      simp only [hh, hk, Spec.isLayoutKind]
    · exact h.2
  step with text_pieces_eq h32 src s1 (alloc.vec.Vec.deref q.items) raw (Spec.nodesOf L) (by rw [hdv]; exact hmeans)
    as ⟨i1, hi1⟩
  split
  · rename_i hge
    have hge' : Spec.textPieces (specSrc src) raw (Spec.nodesOf L) 0 ≥ 2 := by rw [← hi1]; scalar_tac
    step with node_range_extra toks s1 pos q.«end» hg hp hqe hsolf as ⟨range, hrange⟩
    step with add_literal_exact toks s1 { range := range, kind := tree.LiteralKind.Str } none hg hr
      as ⟨r2, s2, k1, k2, k3, k4⟩
    step as ⟨cf2, hcf2⟩
    cases cf2 with
    | Break res =>
      rcases k4 with ⟨he, hbig⟩ | ⟨id, hid, _⟩
      · exact break_alt st toks src seeds pos _ f _ s1 s2 r2 k1 k2
          (fun e he' => ⟨by rw [he] at he'; cases he'; rfl, hbig⟩) res hcf2
      · rw [hid] at hcf2
        cases res with
        | Ok x => exact nomatch x
        | Err e => simp [unbranch] at hcf2
    | Continue val2 =>
      have hr2 : r2 = .Ok val2 := by simp [hcf2, unbranch]
      rcases k4 with ⟨he, _⟩ | ⟨id, hid, hid2, hv2⟩
      · rw [he] at hr2; cases hr2
      · rw [hid] at hr2
        cases hr2
        step as ⟨r3, hr3⟩
        subst hr3
        have hsole : 0 < q.«end».val ∧ ∃ h : q.«end».val - 1 < toks.val.length,
            Spec.isLayoutKind (toks.val[q.«end».val - 1]).kind = false := by
          refine ⟨by scalar_tac, hsolf (by
            rcases hsol with h | h
            · scalar_tac
            · scalar_tac)⟩
        refine ⟨k1, k2, ⟨by scalar_tac, hqe, ?_⟩, hsole, ⟨by rw [k3]; exact MemoCorrect.grow hm k2.2, by rw [k3]; exact hms⟩,
          .seq [.tok pos.val, .list L], hev, ?_⟩
        · rw [viewOf_nodes hv2]
          simp [hid2]
        · have hid' : val2.val = (viewOf s1).nodes.length := by simpa [viewOf, treeView] using hid2
          have hm5 := str_constant_means (viewOf s1) val2 { range := range, kind := tree.LiteralKind.Str } none
            .Str hid' rfl
          rw [← hv2] at hm5
          refine ⟨.constant .Str (specSpan range), ?_, hm5⟩
          simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.fullFormatSpecAction]
          rw [← hraw]
          simp [hge', hrange]
  · rename_i hlt
    have hlt' : ¬ Spec.textPieces (specSrc src) raw (Spec.nodesOf L) 0 ≥ 2 := by rw [← hi1]; scalar_tac
    step with joined_values_content h32 toks src s1 (alloc.vec.Vec.deref q.items) raw (Spec.nodesOf L) hg hr
      (by rw [hdv]; exact hmeans) as ⟨r2, s2, h1, h2, hm2, h3, h4⟩
    step as ⟨cf2, hcf2⟩
    cases cf2 with
    | Break res => exact break_alt st toks src seeds pos _ f _ s1 s2 r2 h1 h2 h3 res hcf2
    | Continue val2 =>
      have hr2 : r2 = .Ok val2 := by simp [hcf2, unbranch]
      obtain ⟨h4a, h4b⟩ := h4 val2 hr2
      have hdv2 : (alloc.vec.Vec.deref val2).val = val2.val := by simp [alloc.vec.Vec.deref]
      have hdl2 := vec_deref_length val2
      have hcap : (alloc.vec.Vec.new string.Item).val.length + (alloc.vec.Vec.deref val2).length ≤ Usize.max := by
        have hn : (alloc.vec.Vec.new string.Item).val = [] := rfl
        rw [hn, hdl2, List.length_nil]
        scalar_tac
      step with nodes_items_content h32 s2 (alloc.vec.Vec.new string.Item) [] (alloc.vec.Vec.deref val2) _
        (ItemsMean.nil _) hcap (by rw [hdv2]; exact h4b) as ⟨items, hitems⟩
      have hdi : (alloc.vec.Vec.deref items).val = items.val := by simp [alloc.vec.Vec.deref]
      step with fold_items_content toks s2 (alloc.vec.Vec.deref items) _ h1 hr (by rw [hdi]; exact hitems)
        as ⟨r3, s3, g1, g2, gm, g3, g4⟩
      step as ⟨cf3, hcf3⟩
      cases cf3 with
      | Break res => exact break_alt st toks src seeds pos _ f _ s1 s3 r3 g1 (h2.trans g2) g3 res hcf3
      | Continue val3 =>
        have hr3 : r3 = .Ok val3 := by simp [hcf3, unbranch]
        have g4a := g4 val3 hr3
        step with add_list_content toks s3 (alloc.vec.Vec.deref val3) g1 hr as ⟨r4, s4, l1, l2, lm, l4, l5⟩
        step as ⟨cf4, hcf4⟩
        cases cf4 with
        | Break res => exact break_alt st toks src seeds pos _ f _ s1 s4 r4 l1 ((h2.trans g2).trans l2) l4 res hcf4
        | Continue nl =>
          have hr4 : r4 = .Ok nl := by simp [hcf4, unbranch]
          obtain ⟨hv4, hs4, hl4⟩ := l5 nl hr4
          step with finish_extra toks s4 (tree.NodeKind.Expr (tree.Expr.JoinedStr nl)) pos q.«end» l1 hr hp hqe hsolf
            as ⟨r5, s5, f1, f2, fm, f4⟩
          have hgrow : Grow s1 s5 := (((h2.trans g2).trans l2).trans f2)
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, range, hv5, hrange⟩
          · exact altpost_err st toks src seeds pos _ f _ s1 s5 _ f1 hgrow rfl hbig
          · have hmemo : s5.memo = s1.memo := by rw [fm, lm, gm, hm2]
            have hsole : 0 < q.«end».val ∧ ∃ h : q.«end».val - 1 < toks.val.length,
                Spec.isLayoutKind (toks.val[q.«end».val - 1]).kind = false := by
              refine ⟨by scalar_tac, hsolf (by
                rcases hsol with h | h
                · scalar_tac
                · scalar_tac)⟩
            refine ⟨f1, hgrow, ⟨by scalar_tac, hqe, ?_⟩, hsole, ⟨by rw [hmemo]; exact MemoCorrect.grow hm hgrow.2, by rw [hmemo]; exact hms⟩,
              .seq [.tok pos.val, .list L], hev, ?_⟩
            · rw [viewOf_nodes hv5]
              simp [hid]
            · have hdv3 : (alloc.vec.Vec.deref val3).val = val3.val := by simp [alloc.vec.Vec.deref]
              have hm3 : MeansAll (viewOf s4) (alloc.vec.Vec.deref val3).val
                  (Spec.foldItems ([] ++ (Spec.joinedValues (specSrc src) raw (Spec.nodesOf L)).map Spec.nodeItem)) := by
                rw [hdv3]
                exact g4a.grow l2.2
              obtain ⟨K, hK⟩ := hm3
              have hm4 := hK K (Nat.le_refl _)
              have hid' : id.val = (viewOf s4).nodes.length := by simpa [viewOf, treeView] using hid
              have hs : slice (viewOf s4).lists nl.start.val nl.len.val = some (alloc.vec.Vec.deref val3).val := by
                simp only [hv4, hs4, hl4]
                exact slice_append _ _
              have hj := fstr_joined_means (viewOf s4) id nl range _ _ K hid' hs hm4
              rw [← hv5] at hj
              refine ⟨.ext "JoinedStr" (Spec.foldItems ((Spec.joinedValues (specSrc src) raw (Spec.nodesOf L)).map
                Spec.nodeItem)) (specSpan range), ?_, ?_⟩
              · simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
                  Spec.fullFormatSpecAction]
                rw [hrange, ← hraw]
                simp [hlt']
              · simpa using hj

end seedbed_python.parser
