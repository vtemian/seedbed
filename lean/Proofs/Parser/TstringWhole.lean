import Proofs.Parser.TstringFullStep
import Proofs.Parser.FstringWholeStar
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tmpl_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.TemplateStr nl), range⟩) id (.ext "TemplateStr" vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.TemplateStr nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vs :=
    listMapM_le (fun a' => meaning_le (View.Sub.push l ⟨.Expr (.TemplateStr nl), range⟩) k a') ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

def tstringAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .TstringStart, .star (.ref .tstring_middle), .tok .TstringEnd]

def TstrQ (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop :=
  fun nodes t hit => ActQ st (specSrc src) (specToks toks) .tstring pos.val nodes (.alt 0 t) hit

def tstringTail (source : Slice U8) (state1 : Parser) (pos : Usize) (val1 : Sequence) :
    Result ((core.result.Result (Option (Hit tree.NodeId)) error.ParseError) × Parser) := do
  let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token) state1.tokens pos
  let raw ← string.prefix_has source t.range 114#u8 82#u8
  let s := alloc.vec.Vec.deref val1.items
  let (r2, state2) ← string.joined_values source state1 s raw
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let s1 := alloc.vec.Vec.deref val2
    let (r3, state3) ← action.add_list state2 s1
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let i1 ← val1.«end» + 1#usize
      action.finish state3 (tree.NodeKind.Expr (tree.Expr.TemplateStr val3)) pos i1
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

theorem tstring_tail_spec (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (pos : Usize) (f : Nat) (s1 : Parser) (q : Sequence)
    (L : List (Spec.PTree Spec.Value)) (hg : Good toks s1) (hp : pos.val < toks.val.length)
    (hqe : q.«end».val < toks.val.length) (hqp : pos.val + 1 ≤ q.«end».val)
    (hkend : (toks.val[q.«end».val]'hqe).kind = .TstringEnd)
    (hmeans : MeansAll (viewOf s1) q.items.val (Spec.nodesOf L))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n tstringAlt)
      (.ok (.seq [.tok pos.val, .list L, .tok q.«end».val]) (q.«end».val + 1)))
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val) :
    tstringTail src s1 pos q ⦃ r s' => AltPost st toks src seeds pos
      (fun n => cx st (specSrc src) (specToks toks) pos.val n tstringAlt) f (TstrQ st src toks pos) s1 r s' ⦄ := by
  unfold tstringTail
  have ht := hg.1
  step as ⟨t, ht'⟩
  have htt : t = toks.val[pos.val] := by
    subst ht
    rw [ht']
  step with prefix_has_eq src t.range 114#u8 82#u8 as ⟨raw, hraw⟩
  have hdv : (alloc.vec.Vec.deref q.items).val = q.items.val := by simp [alloc.vec.Vec.deref]
  step with joined_values_content h32 toks src s1 (alloc.vec.Vec.deref q.items) raw (Spec.nodesOf L) hg hr
    (by rw [hdv]; exact hmeans) as ⟨r2, s2, h1, h2, hm2, h3, h4⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break res => exact break_alt st toks src seeds pos _ f _ s1 s2 r2 h1 h2 h3 res hcf2
  | Continue val2 =>
    have hr2 : r2 = .Ok val2 := by simp [hcf2, unbranch]
    obtain ⟨h4a, h4b⟩ := h4 val2 hr2
    have hdv2 : (alloc.vec.Vec.deref val2).val = val2.val := by simp [alloc.vec.Vec.deref]
    step with add_list_content toks s2 (alloc.vec.Vec.deref val2) h1 hr as ⟨r4, s4, l1, l2, lm, l4, l5⟩
    step as ⟨cf4, hcf4⟩
    cases cf4 with
    | Break res => exact break_alt st toks src seeds pos _ f _ s1 s4 r4 l1 (h2.trans l2) l4 res hcf4
    | Continue nl =>
      have hr4 : r4 = .Ok nl := by simp [hcf4, unbranch]
      obtain ⟨hv4, hs4, hl4⟩ := l5 nl hr4
      step as ⟨i1, hi1⟩
      have hsolf : q.«end».val + 1 - 1 < toks.val.length ∧
          Spec.isLayoutKind (toks.val[q.«end».val + 1 - 1]'(by scalar_tac)).kind = false := by
        refine ⟨by scalar_tac, ?_⟩
        have hh : q.«end».val + 1 - 1 = q.«end».val := by scalar_tac
        simp only [hh, hkend, Spec.isLayoutKind]
      have hsolf' : pos.val < i1.val → ∃ h : i1.val - 1 < toks.val.length,
          Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
        intro _
        have hh : i1.val - 1 = q.«end».val := by scalar_tac
        refine ⟨by scalar_tac, ?_⟩
        simp only [hh, hkend, Spec.isLayoutKind]
      step with finish_extra toks s4 (tree.NodeKind.Expr (tree.Expr.TemplateStr nl)) pos i1 l1 hr hp
        (by scalar_tac) hsolf' as ⟨r5, s5, f1, f2, fm, f4⟩
      have hgrow : Grow s1 s5 := ((h2.trans l2).trans f2)
      rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, range, hv5, hrange⟩
      · exact altpost_err st toks src seeds pos _ f _ s1 s5 _ f1 hgrow rfl hbig
      · have hmemo : s5.memo = s1.memo := by rw [fm, lm, hm2]
        refine ⟨f1, hgrow, ⟨by scalar_tac, by scalar_tac, ?_⟩, ⟨by scalar_tac, hsolf' (by scalar_tac)⟩,
          ⟨by rw [hmemo]; exact MemoCorrect.grow hm hgrow.2, by rw [hmemo]; exact hms⟩,
          .seq [.tok pos.val, .list L, .tok q.«end».val], by rw [hi1]; exact hev, ?_⟩
        · rw [viewOf_nodes hv5]
          simp [hid]
        · have hm3 : MeansAll (viewOf s4) (alloc.vec.Vec.deref val2).val
              (Spec.joinedValues (specSrc src) raw (Spec.nodesOf L)) := by
            rw [hdv2]
            exact h4b.grow l2.2
          obtain ⟨K, hK⟩ := hm3
          have hm4 := hK K (Nat.le_refl _)
          have hid' : id.val = (viewOf s4).nodes.length := by simpa [viewOf, treeView] using hid
          have hs : slice (viewOf s4).lists nl.start.val nl.len.val = some (alloc.vec.Vec.deref val2).val := by
            simp only [hv4, hs4, hl4]
            exact slice_append _ _
          have hj := tmpl_means (viewOf s4) id nl range _ _ K hid' hs hm4
          rw [← hv5] at hj
          refine ⟨.ext "TemplateStr" (Spec.joinedValues (specSrc src) raw (Spec.nodesOf L)) (specSpan range), ?_, ?_⟩
          · simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
              Spec.tstringAction]
            rw [hrange, tokSpan_spec toks pos.val hp, ← htt, hraw]
            have hii : i1.val = q.«end».val + 1 := hi1
            simp [hii]
          · simpa using hj

end seedbed_python.parser
