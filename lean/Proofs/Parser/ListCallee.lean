import Proofs.Parser.ListFile
import Proofs.Parser.Group
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem set_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl.start.val nl.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.Set nl), range⟩) id (.set vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Set nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.Set nl), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

def setAlt : Spec.Peg Spec.Rule := .seq [.tok .Lbrace, .ref .star_named_expressions, .tok .Rbrace]

def setTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 => do
    let i1 ← after + 1#usize
    action.finish state2 (tree.NodeKind.Expr (tree.Expr.Set val2)) pos i1
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

def setBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Lbrace
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← expression.parse_star_named_expressions source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some items =>
        let b1 ← parser.«at» state1 items.«end» token.TokenKind.Rbrace
        if b1
        then setTail state1 items.value pos items.«end»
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

theorem parse_set_eq : expression.parse_set = viaDescend setBody := by
  funext src s pos x
  unfold expression.parse_set viaDescend setBody setTail
  rfl

theorem set_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) (hg : Good toks s1)
    (hle : pos.val ≤ after.val) (hlt : after.val < toks.val.length) (vs : List Spec.Node)
    (hmv : MeansAll (viewOf s1) body.val vs) :
    setTail s1 body pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = after.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.set vs (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
          (toks.val[after.val]).range.«end»⟩))) ⦄ := by
  unfold setTail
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
    step with finish_range toks s2 (.Expr (.Set val2)) pos i g1 hr (by scalar_tac) (by scalar_tac)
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
        refine set_means (viewOf s2) id val2 _ body.val vs K (by simpa [viewOf, treeView] using hid)
          ?_ (hK K (Nat.le_refl _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this


theorem lc_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : AgreesL st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [kont, resOf]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

theorem lc_none (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (a : SpecAns st (specSrc src) (specToks toks) N q .noMatch) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) .fail :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simp [kont, resOf]))

theorem lc_yes (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q after : Nat) (vs : List Spec.Node) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (T : Spec.Res Spec.Value)
    (a : SpecAns st (specSrc src) (specToks toks) N q (.matched (.nodes vs) after))
    (hT : ∀ n, SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val (.nodes vs)]) after = some T) :
    Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) T :=
  eventually_bind (ev_run a) (eventually_const (fun n => by simpa [kont, resOf] using hT n))

theorem setActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .set p q (.alt 0 (.seq [.tok a, .val (.nodes ns), .tok b])) =
      .node (.set ns (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.setAction]

theorem set_body (st : Spec.Stubs) : (Spec.grammar st).body .set = .choice ([] ++ [setAlt]) := rfl

theorem set_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .set = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]


theorem set_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .set seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hL : ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions x) :
    AltSpec st toks src seeds pos setBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n setAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .set pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold setBody
  step with at_kind_spec s pos .Lbrace (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lbrace ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n setAlt) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .star_named_expressions).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rbrace] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hL seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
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
        obtain ⟨h31, h32, h33, h34⟩ := g3
        step with at_kind_spec s1 inner.«end» .Rbrace
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 inner.«end».val .Rbrace g1.1 hlt1 hk1
          have hlt1' : inner.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[inner.«end».val]).kind = .Rbrace := by
            have := g1.1
            subst this
            exact hk1
          step with set_tail_spec toks hr s1 inner.value pos inner.«end» g1 (by scalar_tac) hlt1' vs hmv
            as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
          · have e0 : i2.val - 1 = inner.«end».val := by scalar_tac
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .val (.nodes vs), .tok inner.«end».val], ?_, ?_⟩
            · simp only [e0, hkt, Spec.isLayoutKind]
            · exact lc_yes st toks src _ _ _ vs _ _ _ hsa (fun n => by
                simp [SQ_tok, hk1', SQ_nil, hi2])
            · refine ⟨_, setActionHolds st _ _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                (by simp only [e0, hkt, Spec.isLayoutKind])]
              simpa only [e0] using hmean
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val .Rbrace g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_yes st toks src _ _ _ vs _ _ _ hsa (fun n => by
            simp [SQ_tok, hk1'])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lbrace ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, setAlt, Spec.exec, Spec.execSeq, hk'])⟩


theorem set_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hL : ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions x) :
    RawSpec st toks src .set setBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .set _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (set_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hL))
  rw [chain_run st _ _ .set pos.val [] setAlt (set_not_leftRec st) (set_body st) n]
  rfl

theorem parse_set_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions c) :
    RuleSpec st toks src .set expression.parse_set b := by
  rw [parse_set_eq]
  exact desc_rule_step st toks src .set setBody b (fun c hc => set_raw_step st toks src hr c (hL c hc))

end seedbed_python.parser
