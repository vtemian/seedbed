import Proofs.Parser.ListCallee
import Proofs.Parser.Ahead
import Proofs.Parser.DelTargetsSolid
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem delete_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl.start.val nl.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Stmt (.Delete nl), range⟩) id (.deleteStmt vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Delete nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Stmt (.Delete nl), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

def delAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .KwDel, .ref .del_targets, .ahead (.choice [.tok .Semi, .tok .Newline])]

def delTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    action.finish state2 (tree.NodeKind.Stmt (tree.Stmt.Delete val2)) pos after
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

def delBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.KwDel
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← target.parse_del_targets source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some targets => do
        let b1 ← parser.«at» state1 targets.«end» token.TokenKind.Semi
        if b1
        then delTail state1 targets.value pos targets.«end»
        else do
          let b2 ← parser.«at» state1 targets.«end» token.TokenKind.Newline
          if b2
          then delTail state1 targets.value pos targets.«end»
          else do
            let r2 ← no_match tree.NodeId
            ok (r2, state1)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else do
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_del_stmt_eq : statement.parse_del_stmt = viaDescend delBody := by
  funext src s pos x
  unfold statement.parse_del_stmt viaDescend delBody delTail
  rfl

theorem del_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .del_stmt =
    .choice ([] ++ [delAlt]) := rfl

theorem del_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .del_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem del_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q a : Nat) (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .del_stmt p q (.alt 0 (.seq [.tok a, .val (.nodes ns), .empty])) =
      .node (.deleteStmt ns (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.delStmtAction]

theorem SQ_ahead_semi_newline (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st src toks n [.ahead (.choice [.tok .Semi, .tok .Newline])] acc q =
      if Spec.kindAt toks q = some .Semi ∨ Spec.kindAt toks q = some .Newline
      then some (.ok (.seq (acc ++ [.empty])) q) else some .fail := by
  by_cases h1 : Spec.kindAt toks q = some .Semi
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.execChoice, Spec.aheadRes, h1]
  · by_cases h2 : Spec.kindAt toks q = some .Newline
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.execChoice, Spec.aheadRes, h2]
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.execChoice, Spec.aheadRes, h1, h2]

theorem del_tail_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (s s1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize)
    (vs : List Spec.Node) (f : Nat) (g1 : Good toks s1) (g2 : Grow s s1)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hp : pos.val < toks.val.length) (hlt : pos.val < after.val) (hle : after.val ≤ toks.val.length)
    (hs0 : 0 < after.val) (hs1 : after.val - 1 < toks.val.length)
    (hs2 : Spec.isLayoutKind (toks.val[after.val - 1]).kind = false)
    (hmv : MeansAll (viewOf s1) body.val vs)
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n delAlt)
      (.ok (.seq [.tok pos.val, .val (.nodes vs), .empty]) after.val)) :
    delTail s1 body pos after ⦃ r s2 => AltPost st toks src seeds pos
      (fun n => cx st (specSrc src) (specToks toks) pos.val n delAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .del_stmt pos.val nodes (.alt 0 t) hit)
      s r s2 ⦄ := by
  unfold delTail
  step with add_list_content toks s1 (alloc.vec.Vec.deref body) g1 hr as ⟨r2, s2, a1, a2, a3, a4, a5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := a4 e rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨a1, g2.trans a2, trivial, trivial, trivial, hbig⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨e2, st2, ln2⟩ := a5 val2 rfl
    step with finish_range toks s2 (.Stmt (.Delete val2)) pos after a1 hr hlt hle
      as ⟨r4, s4, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
    · exact ⟨f1, g2.trans (a2.trans f2), trivial, trivial, trivial, hlen⟩
    · refine ⟨f1, g2.trans (a2.trans f2), ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
        ⟨hs0, hs1, hs2⟩, ⟨by rw [f3, a3]; exact MemoCorrect.grow hmem (a2.2.trans f2.2),
          by rw [f3, a3]; exact hms⟩,
        .seq [.tok pos.val, .val (.nodes vs), .empty], hev,
        ⟨.deleteStmt vs (Spec.extra (specToks toks) pos.val after.val), del_actions st _ _ _ _ _, ?_⟩⟩
      rw [extra_range toks pos.val after.val hp hs1 hs0 hs2, hn]
      have hgrow : (viewOf s1).Sub (viewOf s2) := a2.2
      obtain ⟨K, hK⟩ := hmv.grow hgrow
      refine delete_means (viewOf s2) id val2 _ body.val vs K (by simpa [viewOf, treeView] using hid) ?_
        (hK K (Nat.le_refl _))
      rw [e2]
      simp only [st2, ln2, vec_deref_length]
      have := slice_append (viewOf s1).lists body.val
      simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this

theorem del_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .del_stmt seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hL : ListSpec st toks src .del_targets target.parse_del_targets x)
    (hD : DelSolid toks src st x) :
    AltSpec st toks src seeds pos delBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n delAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .del_stmt pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold delBody
  step with at_kind_spec s pos .KwDel (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwDel ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n delAlt) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .del_targets).bind
          (kont st (specSrc src) (specToks toks) n
            [.ahead (.choice [.tok .Semi, .tok .Newline])] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with WP.spec_and
      (hL seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms)
      (hD seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms)
      as ⟨r1, s1, h1, hsol⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    have hi' : i.val = pos.val + 1 := hi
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
        exact ⟨g1, g2, trivial, trivial, trivial,
          lc_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some inner =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        obtain ⟨hs0, hs1, hs2⟩ := hsol
        have hev : ∀ k : token.TokenKind, Spec.kindAt (specToks toks) inner.«end».val = some k →
            (k = .Semi ∨ k = .Newline) →
            Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n delAlt)
              (.ok (.seq [.tok pos.val, .val (.nodes vs), .empty]) inner.«end».val) := by
          intro k hkq hk2
          rw [hF]
          refine lc_yes st toks src _ _ _ vs _ _ _ hsa (fun n => ?_)
          rw [SQ_ahead_semi_newline]
          have : Spec.kindAt (specToks toks) inner.«end».val = some .Semi ∨
              Spec.kindAt (specToks toks) inner.«end».val = some .Newline := by
            rcases hk2 with rfl | rfl <;> simp [hkq]
          simp [this]
        step with at_kind_spec s1 inner.«end» .Semi
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 inner.«end».val .Semi g1.1 hlt1 hk1
          step with del_tail_alt st toks src seeds hr s s1 inner.value pos inner.«end» vs f g1 g2
            g5 g7 hp (by scalar_tac) h32 hs0 hs1 hs2 hmv
            (hev .Semi hk1' (Or.inl rfl)) as ⟨r2, s2, f1⟩
          rw [hF] at f1
          exact f1
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val .Semi g1.1 (fun h => hbb1 (hb1.mpr h))
          step with at_kind_spec s1 inner.«end» .Newline
            (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
          split
          · rename_i hbb2
            obtain ⟨hlt2, hk2⟩ := hb2.mp hbb2
            have hk2' := kindAt_of_at toks s1 inner.«end».val .Newline g1.1 hlt2 hk2
            step with del_tail_alt st toks src seeds hr s s1 inner.value pos inner.«end» vs f g1 g2
              g5 g7 hp (by scalar_tac) h32 hs0 hs1 hs2 hmv
              (hev .Newline hk2' (Or.inr rfl)) as ⟨r2, s2, f1⟩
            rw [hF] at f1
            exact f1
          · rename_i hbb2
            have hk2' := kindAt_of_not_at toks s1 inner.«end».val .Newline g1.1 (fun h => hbb2 (hb2.mpr h))
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_yes st toks src _ _ _ vs _ _ _ hsa (fun n => by
              rw [SQ_ahead_semi_newline]
              simp [hk1', hk2'])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwDel ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, delAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem del_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hL : ListSpec st toks src .del_targets target.parse_del_targets x)
    (hD : DelSolid toks src st x) :
    RawSpec st toks src .del_stmt delBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .del_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (del_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hL hD))
  rw [chain_run st _ _ .del_stmt pos.val [] delAlt (del_stmt_not_leftRec st) (del_stmt_body st) n]
  rfl

theorem parse_del_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .del_targets target.parse_del_targets c)
    (hD : ∀ c, c.val + 1 = b.val → DelSolid toks src st c) :
    RuleSpec st toks src .del_stmt statement.parse_del_stmt b := by
  rw [parse_del_stmt_eq]
  exact desc_rule_step st toks src .del_stmt delBody b (fun c hc => del_raw_step st toks src hr c (hL c hc) (hD c hc))

end seedbed_python.parser
