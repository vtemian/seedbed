import Proofs.Parser.Optional
import Proofs.Parser.Raise
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem assert_means (l : View) (id : tree.NodeId) (test : tree.NodeId) (msg : Option tree.NodeId)
    (tv : Spec.Node) (mv : Option Spec.Node) (range : text.TextRange) (k : Nat)
    (hid : id.val = l.nodes.length) (h1 : meaning l k test = some tv) (h2 : msg.mapM (meaning l k) = some mv) :
    Means (l.push ⟨.Stmt (.Assert test msg), range⟩) id (.assertStmt tv mv (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have h1' : meaning ⟨l.nodes ++ [⟨.Stmt (.Assert test msg), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k test = some tv :=
    meaning_le (View.Sub.push l ⟨.Stmt (.Assert test msg), range⟩) k test tv h1
  have h2' : msg.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Assert test msg), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some mv :=
    optionMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Stmt (.Assert test msg), range⟩) k a) msg mv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h1', h2']
  rfl

theorem assert_means_none (l : View) (id e : tree.NodeId) (range : text.TextRange) (ev : Spec.Node)
    (hid : id.val = l.nodes.length) (h : Means l e ev) :
    Means (l.push ⟨.Stmt (.Assert e none), range⟩) id (.assertStmt ev none (specSpan range)) := by
  obtain ⟨k, hk⟩ := h
  exact assert_means l id e none ev none range k hid hk rfl

theorem assert_means_some (l : View) (id e c : tree.NodeId) (range : text.TextRange) (ev cv : Spec.Node)
    (hid : id.val = l.nodes.length) (h : Means l e ev) (h' : Means l c cv) :
    Means (l.push ⟨.Stmt (.Assert e (some c)), range⟩) id (.assertStmt ev (some cv) (specSpan range)) := by
  obtain ⟨k1, hk1⟩ := h
  obtain ⟨k2, hk2⟩ := h'
  have e1 := meaning_le_gen (View.Sub.refl l) k1 (max k1 k2) (by scalar_tac) _ _ hk1
  have e2 := meaning_le_gen (View.Sub.refl l) k2 (max k1 k2) (by scalar_tac) _ _ hk2
  exact assert_means l id e (some c) ev (some cv) range (max k1 k2) hid e1 (by simp [e2])

theorem assert_message_eq : statement.assert_message = tokThen .Comma expression.parse_expression := by
  funext src s pos x
  unfold statement.assert_message tokThen
  rfl

def assertAlt0 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwAssert, .ref .expression, .opt (preAlt .Comma .expression)]

def assertBody : RuleFn := fun src state pos val => do
  let b ← parser.«at» state pos token.TokenKind.KwAssert
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← parser.expression.parse_expression src state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r2 ← parser.no_match tree.NodeId
        ok (r2, state1)
      | some test => do
        let (r2, state2) ← parser.statement.assert_message src state1 test.«end» val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (msg, «end») ←
            match val2 with
            | none => ok (none, test.«end»)
            | some hit => ok (some hit.value, hit.«end»)
          parser.action.finish state2 (tree.NodeKind.Stmt (tree.Stmt.Assert test.value msg)) pos «end»
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (parser.Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
          ok (r3, state2)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (parser.Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else do
    let r1 ← parser.no_match tree.NodeId
    ok (r1, state)

theorem parse_assert_stmt_eq : statement.parse_assert_stmt = viaDescend assertBody := by
  funext src s pos x
  unfold statement.parse_assert_stmt viaDescend assertBody
  rfl

theorem assert_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .assert_stmt =
    .choice ([] ++ [assertAlt0]) := rfl

theorem assert_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .assert_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem assert_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q t a, (Spec.grammar st).action src toks .assert_stmt p q
      (.alt 0 (.seq [.tok t, .val (.node a), .opt none])) =
        .node (.assertStmt a none (Spec.extra toks p q))) ∧
    (∀ p q t u a b, (Spec.grammar st).action src toks .assert_stmt p q
      (.alt 0 (.seq [.tok t, .val (.node a), .opt (some (.seq [.tok u, .val (.node b)]))])) =
        .node (.assertStmt a (some b) (Spec.extra toks p q))) := by
  refine ⟨fun p q t a => ?_, fun p q t u a b => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.assertStmtAction]

theorem assert_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .assert_stmt seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hE : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos assertBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n assertAlt0) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .assert_stmt pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold assertBody
  rw [assert_message_eq]
  step with at_kind_spec s pos .KwAssert (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as
    ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwAssert ht hlt hkk
    step as ⟨i1, hi1⟩
    step with hE seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
      (by rw [hi1]; exact next_lt_at he ht hlt hkk (by simp)) hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi1] at g6
    have hAA := agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        subst_vars
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        cases e <;> exact lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hAA (by simp [resErr]))
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hAA (by simp))⟩
      | some exc =>
        simp only []
        obtain ⟨ev, hsa, hmv⟩ := g6
        have hev := ev_run hsa
        obtain ⟨g31, g32, g33⟩ := g3
        step with tok_then_alt st toks src seeds .Comma .expression expression.parse_expression exc.«end» y f
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
          (SeedsFit.later hfit (by scalar_tac)) hE s1 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, h2⟩
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h2
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            subst_vars
            refine ⟨k1, g2.trans k2, trivial, trivial, trivial, ?_⟩
            cases e with
            | InvalidSyntax o =>
              exact lift_tok st _ _ _ _ _ _ _ hk' (lift_ref st _ _ _ _ _ _ _ _ _ hev
                (opt_error st _ _ .Comma .expression _ _ k6))
            | TooDeep o =>
              exact lift_tok st _ _ _ _ _ _ _ hk' (lift_ref st _ _ _ _ _ _ _ _ _ hev
                (opt_none st _ _ .Comma .expression _ _ _ k6))
            | TooLarge => exact k6
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step with finish_range toks s2 (.Stmt (.Assert exc.value none)) pos exc.«end» k1 hr
              (by scalar_tac) g32 as ⟨r4, s4, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := g4
              refine ⟨f1, g2.trans (k2.trans f2), ⟨by scalar_tac, g32, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3]; exact MemoCorrect.grow k5.1 f2.2, by rw [f3]; exact k5.2⟩,
                .seq [.tok pos.val, .val (.node ev), .opt none],
                lift_tok_ev st _ _ _ _ _ _ hk' (lift_ref_ev st _ _ _ _ _ _ _ _ hev
                  (opt_fail st _ _ .Comma .expression _ _ k6)),
                ⟨.assertStmt ev none (Spec.extra (specToks toks) pos.val exc.«end».val),
                  (assert_actions st _).1 _ _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val exc.«end».val hpl hel hs0 hs2, hn]
              exact assert_means_none (viewOf s2) id exc.value _ ev hid (hmv.grow k2.2)
          | some cause =>
            simp only []
            obtain ⟨t', hev2, cv, htv, hmc⟩ := k6
            subst htv
            obtain ⟨k31, k32, k33⟩ := k3
            step with finish_range toks s2 (.Stmt (.Assert exc.value (some cause.value))) pos
              cause.«end» k1 hr (by scalar_tac) k32 as ⟨r4, s4, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := k4
              refine ⟨f1, g2.trans (k2.trans f2), ⟨by scalar_tac, k32, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3]; exact MemoCorrect.grow k5.1 f2.2, by rw [f3]; exact k5.2⟩,
                .seq [.tok pos.val, .val (.node ev), .opt (some (.seq [.tok exc.«end».val, .val (.node cv)]))],
                lift_tok_ev st _ _ _ _ _ _ hk' (lift_ref_ev st _ _ _ _ _ _ _ _ hev
                  (opt_hit st _ _ .Comma .expression _ _ _ _ hev2)),
                ⟨.assertStmt ev (some cv) (Spec.extra (specToks toks) pos.val cause.«end».val),
                  (assert_actions st _).2 _ _ _ _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val cause.«end».val hpl hel hs0 hs2, hn]
              exact assert_means_some (viewOf s2) id exc.value cause.value _ ev cv hid (hmv.grow k2.2) hmc
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, assertAlt0, Spec.exec, Spec.execSeq,
        kindAt_of_not_at toks s pos.val .KwAssert ht (fun h => hb (hbb.mpr h))])⟩

theorem assert_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .assert_stmt assertBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .assert_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (assert_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hE))
  rw [chain_run st _ _ .assert_stmt pos.val [] assertAlt0
    (assert_stmt_not_leftRec st) (assert_stmt_body st) n]
  rfl

theorem parse_assert_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .assert_stmt statement.parse_assert_stmt b := by
  rw [parse_assert_stmt_eq]
  exact desc_rule_step st toks src .assert_stmt assertBody b
    (fun c hc => assert_raw_step st toks src hr c (hE c hc))

end seedbed_python.parser
