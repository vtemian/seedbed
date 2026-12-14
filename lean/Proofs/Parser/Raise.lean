import Proofs.Parser.Optional
import Proofs.Parser.PassStmt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem raise_means (l : View) (id : tree.NodeId) (exc cause : Option tree.NodeId)
    (ev cv : Option Spec.Node) (range : text.TextRange) (k : Nat) (hid : id.val = l.nodes.length)
    (h1 : exc.mapM (meaning l k) = some ev) (h2 : cause.mapM (meaning l k) = some cv) :
    Means (l.push ⟨.Stmt (.Raise exc cause), range⟩) id (.raise ev cv (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have h1' : exc.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Raise exc cause), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some ev :=
    optionMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Stmt (.Raise exc cause), range⟩) k a) exc ev h1
  have h2' : cause.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Raise exc cause), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some cv :=
    optionMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Stmt (.Raise exc cause), range⟩) k a) cause cv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h1', h2']
  rfl

theorem raise_means_bare (l : View) (id : tree.NodeId) (range : text.TextRange) (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Stmt (.Raise none none), range⟩) id (.raise none none (specSpan range)) :=
  raise_means l id none none none none range 0 hid rfl rfl

theorem raise_means_exc (l : View) (id e : tree.NodeId) (range : text.TextRange) (ev : Spec.Node)
    (hid : id.val = l.nodes.length) (h : Means l e ev) :
    Means (l.push ⟨.Stmt (.Raise (some e) none), range⟩) id (.raise (some ev) none (specSpan range)) := by
  obtain ⟨k, hk⟩ := h
  exact raise_means l id (some e) none (some ev) none range k hid (by simp [hk]) rfl

theorem raise_means_cause (l : View) (id e c : tree.NodeId) (range : text.TextRange) (ev cv : Spec.Node)
    (hid : id.val = l.nodes.length) (h : Means l e ev) (h' : Means l c cv) :
    Means (l.push ⟨.Stmt (.Raise (some e) (some c)), range⟩) id
      (.raise (some ev) (some cv) (specSpan range)) := by
  obtain ⟨k1, hk1⟩ := h
  obtain ⟨k2, hk2⟩ := h'
  have e1 := meaning_le_gen (View.Sub.refl l) k1 (max k1 k2) (by scalar_tac) _ _ hk1
  have e2 := meaning_le_gen (View.Sub.refl l) k2 (max k1 k2) (by scalar_tac) _ _ hk2
  exact raise_means l id (some e) (some c) (some ev) (some cv) range (max k1 k2) hid (by simp [e1])
    (by simp [e2])

theorem raise_cause_eq : statement.raise_cause = tokThen .KwFrom expression.parse_expression := by
  funext src s pos x
  unfold statement.raise_cause tokThen
  rfl

def raiseAlt0 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwRaise, .ref .expression, .opt (preAlt .KwFrom .expression)]

def raiseBody : RuleFn :=
  orElse statement.raise_with_exception (tokElse .KwRaise (finishProd (.Stmt (.Raise none none))) noMatchFn)

theorem parse_raise_stmt_eq : statement.parse_raise_stmt = viaDescend raiseBody := by
  funext src s pos x
  unfold statement.parse_raise_stmt viaDescend raiseBody orElse tokElse noMatchFn finishProd
  rfl

theorem raise_body (st : Spec.Stubs) : (Spec.grammar st).body .raise_stmt =
    .choice ([raiseAlt0] ++ [.seq [.tok .KwRaise]]) := rfl

theorem raise_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .raise_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem raise_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q t a, (Spec.grammar st).action src toks .raise_stmt p q
      (.alt 0 (.seq [.tok t, .val (.node a), .opt none])) =
        .node (.raise (some a) none (Spec.extra toks p q))) ∧
    (∀ p q t u a b, (Spec.grammar st).action src toks .raise_stmt p q
      (.alt 0 (.seq [.tok t, .val (.node a), .opt (some (.seq [.tok u, .val (.node b)]))])) =
        .node (.raise (some a) (some b) (Spec.extra toks p q))) ∧
    (∀ p q t, (Spec.grammar st).action src toks .raise_stmt p q (.alt 1 (.seq [.tok t])) =
        .node (.raise none none (Spec.extra toks p q))) := by
  refine ⟨fun p q t a => ?_, fun p q t u a b => ?_, fun p q t => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.raiseAction]

theorem raise_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .raise_stmt seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hE : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos statement.raise_with_exception y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n raiseAlt0) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .raise_stmt pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold statement.raise_with_exception
  rw [raise_cause_eq]
  step with at_kind_spec s pos .KwRaise (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as
    ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwRaise ht hlt hkk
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
        step with tok_then_alt st toks src seeds .KwFrom .expression expression.parse_expression exc.«end» y f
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
                (opt_error st _ _ .KwFrom .expression _ _ k6))
            | TooDeep o =>
              exact lift_tok st _ _ _ _ _ _ _ hk' (lift_ref st _ _ _ _ _ _ _ _ _ hev
                (opt_none st _ _ .KwFrom .expression _ _ _ k6))
            | TooLarge => exact k6
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step with finish_range toks s2 (.Stmt (.Raise (some exc.value) none)) pos exc.«end» k1 hr
              (by scalar_tac) g32 as ⟨r4, s4, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := g4
              refine ⟨f1, g2.trans (k2.trans f2), ⟨by scalar_tac, g32, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3]; exact MemoCorrect.grow k5.1 f2.2, by rw [f3]; exact k5.2⟩,
                .seq [.tok pos.val, .val (.node ev), .opt none],
                lift_tok_ev st _ _ _ _ _ _ hk' (lift_ref_ev st _ _ _ _ _ _ _ _ hev
                  (opt_fail st _ _ .KwFrom .expression _ _ k6)),
                ⟨.raise (some ev) none (Spec.extra (specToks toks) pos.val exc.«end».val),
                  (raise_actions st _).1 _ _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val exc.«end».val hpl hel hs0 hs2, hn]
              exact raise_means_exc (viewOf s2) id exc.value _ ev hid (hmv.grow k2.2)
          | some cause =>
            simp only []
            obtain ⟨t', hev2, cv, htv, hmc⟩ := k6
            subst htv
            obtain ⟨k31, k32, k33⟩ := k3
            step with finish_range toks s2 (.Stmt (.Raise (some exc.value) (some cause.value))) pos
              cause.«end» k1 hr (by scalar_tac) k32 as ⟨r4, s4, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := k4
              refine ⟨f1, g2.trans (k2.trans f2), ⟨by scalar_tac, k32, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3]; exact MemoCorrect.grow k5.1 f2.2, by rw [f3]; exact k5.2⟩,
                .seq [.tok pos.val, .val (.node ev), .opt (some (.seq [.tok exc.«end».val, .val (.node cv)]))],
                lift_tok_ev st _ _ _ _ _ _ hk' (lift_ref_ev st _ _ _ _ _ _ _ _ hev
                  (opt_hit st _ _ .KwFrom .expression _ _ _ _ hev2)),
                ⟨.raise (some ev) (some cv) (Spec.extra (specToks toks) pos.val cause.«end».val),
                  (raise_actions st _).2.1 _ _ _ _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val cause.«end».val hpl hel hs0 hs2, hn]
              exact raise_means_cause (viewOf s2) id exc.value cause.value _ ev cv hid (hmv.grow k2.2) hmc
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, raiseAlt0, Spec.exec, Spec.execSeq,
        kindAt_of_not_at toks s pos.val .KwRaise ht (fun h => hb (hbb.mpr h))])⟩

theorem raise_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .raise_stmt raiseBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold raiseBody
  refine raw_of_alt st toks src seeds .raise_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x statement.raise_with_exception _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val raiseAlt0)
      (raise_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hE)
      (tok_else_spec st toks src seeds pos x .KwRaise
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (by simp [Spec.isLayoutKind]) _ _ _ (fun _ => some .fail) _ 1 _ hr hp
        (fun nodes hit he' hk hm' => ?_) (finish_prod toks _ _ (fun l id range hid => raise_means_bare l id range hid))
        (noMatch_alt st toks src seeds pos x _ _)))
  · rw [chain_run st _ _ .raise_stmt pos.val [raiseAlt0] (.seq [.tok .KwRaise])
      (raise_not_leftRec st) (raise_body st) n]
    rfl
  · refine ⟨.raise none none (specSpan (toks.val[pos.val]).range), ?_, hm'⟩
    rw [he', (raise_actions st _).2.2, extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])]

theorem parse_raise_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .raise_stmt statement.parse_raise_stmt b := by
  rw [parse_raise_stmt_eq]
  exact desc_rule_step st toks src .raise_stmt raiseBody b
    (fun c hc => raise_raw_step st toks src hr c (hE c hc))

end seedbed_python.parser
