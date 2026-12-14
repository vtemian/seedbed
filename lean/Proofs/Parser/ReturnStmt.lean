import Proofs.Parser.Prefix
import Proofs.Parser.PairLeaf
import Proofs.Parser.YieldExpr
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem return_means (l : View) (id : tree.NodeId) (value : Option tree.NodeId) (vv : Option Spec.Node)
    (range : text.TextRange) (k : Nat) (hid : id.val = l.nodes.length)
    (h : value.mapM (meaning l k) = some vv) :
    Means (l.push ⟨.Stmt (.Return value), range⟩) id (.returnStmt vv (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have h' : value.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Return value), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vv :=
    optionMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Stmt (.Return value), range⟩) k a) value vv h
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h']
  rfl

theorem return_means_none (l : View) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Stmt (.Return none), range⟩) id (.returnStmt none (specSpan range)) :=
  return_means l id none none range 0 hid rfl

theorem return_means_some (l : View) (id e : tree.NodeId) (range : text.TextRange) (ev : Spec.Node)
    (hid : id.val = l.nodes.length) (h : Means l e ev) :
    Means (l.push ⟨.Stmt (.Return (some e)), range⟩) id (.returnStmt (some ev) (specSpan range)) := by
  obtain ⟨k, hk⟩ := h
  exact return_means l id (some e) (some ev) range k hid (by simp [hk])

def returnAlt0 : Spec.Peg Spec.Rule := .seq [.tok .KwReturn, .opt (.ref .star_expressions)]

def returnOptK (p : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => some (.ok (.seq [.tok p, .opt (some t)]) q)
  | .fail => some (.ok (.seq [.tok p, .opt none]) (p + 1))
  | .cutFail => some (.ok (.seq [.tok p, .opt none]) (p + 1))
  | .error => some .error

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem return1_yes (p n : Nat) (hk : Spec.kindAt toks p = some .KwReturn) :
    cx st src toks p n returnAlt0 =
      (Spec.run (Spec.grammar st) src toks n [] (p + 1) .star_expressions).bind (returnOptK p) := by
  simp only [cx, returnAlt0, Spec.exec, Spec.execSeq, Spec.seedFor, hk, ↓reduceIte, Spec.Peg.isCut]
  simp only [Option.bind_some]
  cases hr : Spec.run (Spec.grammar st) src toks n [] (p + 1) Spec.Rule.star_expressions with
  | none => rfl
  | some res => cases res <;> simp [returnOptK, Spec.optRes]

theorem return1_no (p n : Nat) (hk : Spec.kindAt toks p ≠ some .KwReturn) :
    cx st src toks p n returnAlt0 = some .fail := by
  simp [cx, returnAlt0, Spec.exec, Spec.execSeq, hk, Spec.Peg.isCut]

end

def returnBody : RuleFn := fun src state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.KwReturn
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← parser.expression.parse_star_expressions src state i budget
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (value, «end») ←
        match val1 with
        | none => ok (none, i)
        | some hit => ok (some hit.value, hit.end)
      parser.action.finish state1 (tree.NodeKind.Stmt (tree.Stmt.Return value)) pos «end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (parser.Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, state)

theorem parse_return_stmt_eq : statement.parse_return_stmt = viaDescend returnBody := by
  funext src s pos x
  unfold statement.parse_return_stmt viaDescend returnBody
  rfl

theorem return_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .return_stmt =
    .choice ([] ++ [returnAlt0]) := rfl

theorem return_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .return_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem return_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q t, (Spec.grammar st).action src toks .return_stmt p q (.alt 0 (.seq [.tok t, .opt none])) =
        .node (.returnStmt none (Spec.extra toks p q))) ∧
    (∀ p q t a, (Spec.grammar st).action src toks .return_stmt p q
      (.alt 0 (.seq [.tok t, .opt (some (.val (.node a)))])) =
        .node (.returnStmt (some a) (Spec.extra toks p q))) := by
  refine ⟨fun p q t => ?_, fun p q t a => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.returnStmtAction]

theorem return_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .return_stmt seeds pos.val)
    (he : EndsEof toks) (hr : Room toks)
    (hS : RuleSpec st toks src .star_expressions expression.parse_star_expressions y) :
    AltSpec st toks src seeds pos returnBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n returnAlt0) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .return_stmt pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold returnBody
  step with at_kind_spec s pos .KwReturn (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwReturn ht hlt hkk
    have hnx := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i1, hi1⟩
    step with hS seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg (by scalar_tac) hml hm hms as
      ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n returnAlt0) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .star_expressions).bind (returnOptK pos.val) :=
      funext (fun n => return1_yes st _ _ pos.val n hk')
    have hi1' : i1.val = pos.val + 1 := by scalar_tac
    rw [hi1'] at g6
    have hAA := agree_of_agrees (agrees_fuel_le st _ _ .star_expressions _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        rw [hF]
        cases err with
        | InvalidSyntax o => exact eventually_bind hAA (eventually_const (fun _ => rfl))
        | TooDeep o =>
          have h0 : Spec.run (Spec.grammar st) (specSrc src) (specToks s.tokens) f [] (pos.val + 1)
            .star_expressions = none := hAA
          simp only [Agree, resErr, h0, Option.bind_none]
        | TooLarge => exact hAA
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step with finish_range toks s1 (.Stmt (.Return none)) pos i1 g1 hr (by scalar_tac) (by scalar_tac) as
          ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · have hkk' : (toks.val[pos.val]'(by rw [← ht]; exact hlt)).kind = .KwReturn := by
            subst ht; exact hkk
          have hs0 : 0 < i1.val := by scalar_tac
          have hs1 : i1.val - 1 < toks.val.length := by scalar_tac
          have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
            have e : i1.val - 1 = pos.val := by scalar_tac
            simp only [e, hkk', Spec.isLayoutKind]
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
            .seq [.tok pos.val, .opt none], ?_,
            ⟨.returnStmt none (Spec.extra (specToks toks) pos.val i1.val),
              (return_actions st _).1 _ _ _, ?_⟩⟩
          · rw [hF]
            exact eventually_bind hAA (eventually_const (fun _ => by simp [returnOptK, hi1']))
          · rw [extra_range toks pos.val i1.val hpl hel hs0 hs2, hn]
            exact return_means_none (viewOf s1) _ _ hid
      | some hit =>
        simp only []
        have hlt2 : pos.val < hit.«end».val := by have := g3.1; scalar_tac
        step with finish_range toks s1 (.Stmt (.Return (some hit.value))) pos hit.«end» g1 hr hlt2 g3.2.1 as
          ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · obtain ⟨v, hsa, hmv⟩ := g6
          obtain ⟨hs0, hs1, hs2⟩ := g4
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
            .seq [.tok pos.val, .opt (some (.val (.node v)))], ?_,
            ⟨.returnStmt (some v) (Spec.extra (specToks toks) pos.val hit.«end».val),
              (return_actions st _).2 _ _ _ _, ?_⟩⟩
          · rw [hF]
            exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
          · rw [extra_range toks pos.val hit.«end».val hpl hel hs0 hs2, hn]
            exact return_means_some (viewOf s1) _ _ _ v hid hmv
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => return1_no st _ _ pos.val n
      (kindAt_of_not_at toks s pos.val .KwReturn ht (fun h => hb (hbb.mpr h))))⟩

theorem return_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_expressions expression.parse_star_expressions x) :
    RawSpec st toks src .return_stmt returnBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .return_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (return_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hS))
  rw [chain_run st _ _ .return_stmt pos.val [] returnAlt0
    (return_stmt_not_leftRec st) (return_stmt_body st) n]
  rfl

theorem parse_return_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_expressions expression.parse_star_expressions c) :
    RuleSpec st toks src .return_stmt statement.parse_return_stmt b := by
  rw [parse_return_stmt_eq]
  exact desc_rule_step st toks src .return_stmt returnBody b
    (fun c hc => return_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
