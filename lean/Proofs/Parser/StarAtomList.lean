import Proofs.Parser.ListRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem starList_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl.start.val nl.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.List nl .Store), range⟩) id (.list vs .Store (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.List nl .Store), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.List nl .Store), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

def starListTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 => do
    let i1 ← after + 1#usize
    action.finish state2 (tree.NodeKind.Expr (tree.Expr.List val2 tree.ExprContext.Store)) pos i1
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

theorem starList_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) (hg : Good toks s1)
    (hle : pos.val ≤ after.val) (hlt : after.val < toks.val.length) (vs : List Spec.Node)
    (hmv : MeansAll (viewOf s1) body.val vs) :
    starListTail s1 body pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = after.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.list vs .Store (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
          (toks.val[after.val]).range.«end»⟩))) ⦄ := by
  unfold starListTail
  step with add_list_content toks s1 (alloc.vec.Vec.deref body) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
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
    step as ⟨i, hi⟩
    step with finish_range toks s2 (.Expr (.List val2 .Store)) pos i g1 hr (by scalar_tac) (by scalar_tac)
      as ⟨r4, s4, f1, f2, f3, f4⟩
    have hgrow : (viewOf s1).Sub (viewOf s2) := by
      rw [e2]
      exact ⟨List.prefix_refl _, by simp, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
    · exact ⟨f1, g2.trans f2, by rw [f3, g3], Or.inl ⟨rfl, hlen⟩⟩
    · refine ⟨f1, g2.trans f2, by rw [f3, g3], Or.inr ⟨id, i, rfl, by scalar_tac, ?_, ?_⟩⟩
      · rw [viewOf_nodes hv]
        simp [hid]
      · rw [hv]
        obtain ⟨K, hK⟩ := hmv.grow hgrow
        have hp1 : i.val - 1 = after.val := by scalar_tac
        simp only [hp1]
        refine starList_means (viewOf s2) id val2 _ body.val vs K (by simpa [viewOf, treeView] using hid)
          ?_ (hK K (Nat.le_refl _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this




def starListBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Lsqb
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← target.parse_star_targets_list_seq source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (items, «end») ←
        match val1 with
        | none => ok (alloc.vec.Vec.new tree.NodeId, i)
        | some hit => ok (hit.value, hit.«end»)
      let b1 ← parser.«at» state1 «end» token.TokenKind.Rsqb
      if b1
      then starListTail state1 items pos «end»
      else
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state)

def starListAlt : Spec.Peg Spec.Rule := .seq [.tok .Lsqb, .opt (.ref .star_targets_list_seq), .tok .Rsqb]
theorem starListActionSome (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .star_atom p q (.alt 3 (.seq [.tok a, .opt (some (.val (.nodes ns))), .tok b])) =
      .node (.list ns .Store (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starAtomAction]

theorem starListActionNone (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) :
    (Spec.grammar st).action src toks .star_atom p q (.alt 3 (.seq [.tok a, .opt none, .tok b])) =
      .node (.list [] .Store (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.starAtomAction]

theorem starList_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .star_atom seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hL : ListSpec st toks src .star_targets_list_seq target.parse_star_targets_list_seq x) :
    AltSpec st toks src seeds pos starListBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n starListAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .star_atom pos.val nodes (.alt 3 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold starListBody
  step with at_kind_spec s pos .Lsqb (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lsqb ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n starListAlt) = fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref .star_targets_list_seq), .tok .Rsqb]
          [.tok pos.val] (pos.val + 1) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte, List.nil_append]
    rw [hF]
    step with hL seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi'] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial, lco_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step with at_kind_spec s1 i .Rsqb
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 i.val .Rsqb g1.1 hlt1 hk1
          have hlt1' : i.val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hk1'' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Rsqb := by rw [← hi']; exact hk1'
          have hkt : (toks.val[i.val]).kind = .Rsqb := by
            have := g1.1
            subst this
            exact hk1
          step with starList_tail_spec toks hr s1 (alloc.vec.Vec.new tree.NodeId) pos i g1 (by scalar_tac) hlt1' []
            (MeansAll.nil _) as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
          · have e0 : i2.val - 1 = i.val := by scalar_tac
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .opt none, .tok i.val], ?_, ?_⟩
            · simp only [e0, hkt, Spec.isLayoutKind]
            · exact opt_ref_fail st _ _ .star_targets_list_seq [.tok .Rsqb] [.tok pos.val] (pos.val + 1)
                (ev_run g6) (eventually_const (fun n => by simp [SQ_tok, hk1'', SQ_nil, hi', hi2]))
            · refine ⟨_, starListActionNone st _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                (by simp only [e0, hkt, Spec.isLayoutKind])]
              simpa only [e0] using hmean
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 i.val .Rsqb g1.1 (fun h => hbb1 (hb1.mpr h))
          have hk1'' : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .Rsqb := by rw [← hi']; exact hk1'
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, by
            exact opt_ref_fail st _ _ .star_targets_list_seq [.tok .Rsqb] [.tok pos.val] (pos.val + 1)
              (ev_run g6) (eventually_const (fun n => by simp [SQ_tok, hk1'']))⟩
      | some inner =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33, h34⟩ := g3
        step with at_kind_spec s1 inner.«end» .Rsqb
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 inner.«end».val .Rsqb g1.1 hlt1 hk1
          have hlt1' : inner.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[inner.«end».val]).kind = .Rsqb := by
            have := g1.1
            subst this
            exact hk1
          step with starList_tail_spec toks hr s1 inner.value pos inner.«end» g1 (by scalar_tac) hlt1' vs hmv
            as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
          · have e0 : i2.val - 1 = inner.«end».val := by scalar_tac
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .opt (some (.val (.nodes vs))), .tok inner.«end».val], ?_, ?_⟩
            · simp only [e0, hkt, Spec.isLayoutKind]
            · exact opt_ref_ok st _ _ .star_targets_list_seq [.tok .Rsqb] [.tok pos.val] (pos.val + 1)
                inner.«end».val _ (ev_run hsa)
                (eventually_const (fun n => by simp [SQ_tok, hk1', SQ_nil, hi2]))
            · refine ⟨_, starListActionSome st _ _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                (by simp only [e0, hkt, Spec.isLayoutKind])]
              simpa only [e0] using hmean
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val .Rsqb g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, by
            exact opt_ref_ok st _ _ .star_targets_list_seq [.tok .Rsqb] [.tok pos.val] (pos.val + 1)
              inner.«end».val _ (ev_run hsa) (eventually_const (fun n => by simp [SQ_tok, hk1']))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lsqb ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, starListAlt, Spec.exec, Spec.execSeq, hk'])⟩


end seedbed_python.parser
