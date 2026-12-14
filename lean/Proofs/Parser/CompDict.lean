import Proofs.Parser.CompGenexp
import Proofs.Parser.KvPair
import Proofs.Parser.KvDictRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def dictAltS : Spec.Peg Spec.Rule :=
  .seq [.tok .Lbrace, .ref .kvpair, .ref .for_if_clauses, .tok .Rbrace]

def dcTail (state2 : Parser) (key value : tree.NodeId) (body : alloc.vec.Vec tree.NodeId)
    (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r3, state3) ← action.add_list state2 s
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 => do
    let i1 ← after + 1#usize
    action.finish state3 (tree.NodeKind.Expr (tree.Expr.DictComp key value val3)) pos i1
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state3)

def dictcompBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Lbrace
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← display.parse_kvpair source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some pair =>
        let (o, value) := pair.value
        match o with
        | none =>
          let r2 ← no_match tree.NodeId
          ok (r2, state1)
        | some key =>
          let (r2, state2) ← comprehension.parse_for_if_clauses source state1 pair.«end» val
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            match val2 with
            | none =>
              let r3 ← no_match tree.NodeId
              ok (r3, state2)
            | some clauses =>
              let b1 ← parser.«at» state2 clauses.«end» token.TokenKind.Rbrace
              if b1
              then dcTail state2 key value clauses.value pos clauses.«end»
              else
                let r3 ← no_match tree.NodeId
                ok (r3, state2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
            ok (r3, state2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_dictcomp_eq : expression.parse_dictcomp = viaDescend dictcompBody := by
  funext src s pos x
  unfold expression.parse_dictcomp viaDescend dictcompBody dcTail
  rfl

theorem dictcomp_means (l : View) (id kk vv : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (a b : Spec.Node) (vs : List Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hk : meaning l k kk = some a) (hv : meaning l k vv = some b) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.DictComp kk vv nl), range⟩) id (.ext "DictComp" (a :: b :: vs) (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.DictComp kk vv nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.DictComp kk vv nl), range⟩) k a) ids vs hm
  have hk' : meaning ⟨l.nodes ++ [⟨.Expr (.DictComp kk vv nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k kk = some a :=
    meaning_le (View.Sub.push l ⟨.Expr (.DictComp kk vv nl), range⟩) k kk a hk
  have hv' : meaning ⟨l.nodes ++ [⟨.Expr (.DictComp kk vv nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k vv = some b :=
    meaning_le (View.Sub.push l ⟨.Expr (.DictComp kk vv nl), range⟩) k vv b hv
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', hk', hv']
  rfl

theorem dc_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks)
    (s1 : Parser) (kk vv : tree.NodeId) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize)
    (hg : Good toks s1) (hle : pos.val ≤ after.val) (hlt : after.val < toks.val.length)
    (a b : Spec.Node) (vs : List Spec.Node) (hmk : Means (viewOf s1) kk a) (hmvv : Means (viewOf s1) vv b)
    (hmv : MeansAll (viewOf s1) body.val vs) :
    dcTail s1 kk vv body pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = after.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.ext "DictComp" (a :: b :: vs) (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
          (toks.val[after.val]).range.«end»⟩))) ⦄ := by
  unfold dcTail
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
    step with finish_range toks s2 (.Expr (.DictComp kk vv val2)) pos i g1 hr (by scalar_tac) (by scalar_tac)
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
        obtain ⟨k1, hk1⟩ := hmk.grow hgrow
        obtain ⟨k2, hk2⟩ := hmvv.grow hgrow
        have hp1 : i.val - 1 = after.val := by scalar_tac
        simp only [hp1]
        refine dictcomp_means (viewOf s2) id kk vv val2 _ body.val a b vs (max K (max k1 k2))
          (by simpa [viewOf, treeView] using hid) ?_
          (meaning_le_gen (View.Sub.refl _) k1 _ (by scalar_tac) _ _ hk1)
          (meaning_le_gen (View.Sub.refl _) k2 _ (by scalar_tac) _ _ hk2)
          (hK _ (Nat.le_max_left _ _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this

theorem ng_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (N : Spec.Rule) (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : AgreesG (T := KvT) st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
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

theorem agree_afterV (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N C : Spec.Rule) (p q : Nat)
    (w : Spec.Value) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsa : SpecAns st src toks N p (.matched w q))
    (h : Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] q C).bind
      (kont st src toks n rest (acc ++ [.val w]))) f Q L r) :
    Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind
      (kont st src toks n (.ref C :: rest) acc)) f Q L r :=
  agree_bind (mono_run st _ _ p N) (ev_run hsa) (by simpa only [resOf, kont_ref] using h)

theorem ev_afterV (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N C : Spec.Rule) (p q : Nat)
    (w : Spec.Value) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    {x : Spec.Res Spec.Value}
    (hsa : SpecAns st src toks N p (.matched w q))
    (h : Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] q C).bind
      (kont st src toks n rest (acc ++ [.val w]))) x) :
    Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind
      (kont st src toks n (.ref C :: rest) acc)) x :=
  eventually_bind (ev_run hsa) (by simpa only [resOf, kont_ref] using h)

theorem kvpair_not_none_key (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (v : Spec.Value) (vn : Spec.Node) (h : SpecAns st src toks .kvpair p (.matched v q)) : v ≠ .pair none vn := by
  obtain ⟨n0, hn⟩ := h
  have h1 := hn (n0 + 1) (Nat.le_succ _)
  unfold Spec.parseRule at h1
  rw [Spec.run_succ] at h1
  simp only [kv_not_leftRec st, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h1
  obtain ⟨a, ⟨r0, _, rfl⟩, ho⟩ := h1
  cases r0 with
  | ok t q' =>
    simp only [Spec.ruleRes, Spec.Res.outcome, Spec.Outcome.matched.injEq] at ho
    rintro rfl
    obtain ⟨ho1, -⟩ := ho
    simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction] at ho1
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at ho1
    unfold Spec.kvpairAction at ho1
    split at ho1 <;> simp at ho1
  | fail => simp [Spec.ruleRes, Spec.Res.outcome] at ho
  | cutFail => simp [Spec.ruleRes, Spec.Res.outcome] at ho
  | error => simp [Spec.ruleRes, Spec.Res.outcome] at ho


theorem dictcomp_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (k v : Spec.Node)
    (gs : List Spec.Node) :
    (Spec.grammar st).action src toks .dictcomp p q
      (.alt 0 (.seq [.tok a, .val (.pair (some k) v), .val (.nodes gs), .tok b])) =
      .node (.ext "DictComp" (k :: v :: gs) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.dictcompAction]

theorem dictcomp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .dictcomp seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hK : SpecG st toks src .kvpair display.parse_kvpair x)
    (hC : ListSpec st toks src .for_if_clauses comprehension.parse_for_if_clauses x) :
    AltSpec st toks src seeds pos dictcompBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n dictAltS) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dictcomp pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold dictcompBody
  step with at_kind_spec s pos .Lbrace (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lbrace ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n dictAltS) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) .kvpair).bind
          (kont st (specSrc src) (specToks toks) n [.ref .for_if_clauses, .tok .Rbrace] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hK seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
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
        exact ⟨g1, g2, trivial, trivial, trivial, ng_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some pair =>
        obtain ⟨⟨o, value⟩, pend⟩ := pair
        simp only []
        obtain ⟨w, hsa, ko, vn, rfl, hmo, hmn⟩ := g6
        cases o with
        | none =>
          have hko : ko = none := by
            cases ko with
            | none => rfl
            | some a => exact absurd hmo (by simp [MeansO])
          subst hko
          exact absurd rfl (kvpair_not_none_key st _ _ _ _ _ vn hsa)
        | some key =>
          have hko : ∃ a, ko = some a ∧ Means (viewOf s1) key a := by
            cases ko with
            | none => exact absurd hmo (by simp [MeansO])
            | some a => exact ⟨a, rfl, hmo⟩
          obtain ⟨a, rfl, hmk⟩ := hko
          obtain ⟨h31, h32, h33⟩ := g3
          have hel : pend.val < toks.val.length := solidEnd_lt he g4
          step with hC seeds s1 pend he (SeedsFit.later hfit (by scalar_tac)) g1 hel
            (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, kk⟩
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := kk
          step as ⟨cf2, hcf2⟩
          cases cf2 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err err =>
              simp only [unbranch] at hcf2
              subst hcf2
              step*
              obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
              exact ⟨c1, g2.trans c2, trivial, trivial, trivial,
                agree_afterV st _ _ _ _ _ _ _ _ _ _ hsa (lc_err st toks src _ _ _ _ hf _ _ _ _ c6)⟩
          | Continue val2 =>
            simp only [unbranch] at hcf2
            subst hcf2
            cases val2 with
            | none =>
              simp only []
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
              exact ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩,
                ev_afterV st _ _ _ _ _ _ _ _ _ hsa (lc_none st toks src _ _ _ _ c6)⟩
            | some clauses =>
              simp only []
              obtain ⟨vs, hsc, hmc⟩ := c6
              obtain ⟨d1, d2, d3, d4⟩ := c3
              step with at_kind_spec s2 clauses.«end» .Rbrace
                (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
              split
              · rename_i hbb1
                obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
                have hk1' := kindAt_of_at toks s2 clauses.«end».val .Rbrace c1.1 hlt1 hk1
                have hlt1' : clauses.«end».val < toks.val.length := by rw [← c1.1]; exact hlt1
                have hkt : (toks.val[clauses.«end».val]).kind = .Rbrace := by
                  have := c1.1
                  subst this
                  exact hk1
                step with dc_tail_spec toks hr s2 key value clauses.value pos clauses.«end» c1
                  (by scalar_tac) hlt1' a vn vs (hmk.grow c2.2) (hmn.grow c2.2) hmc
                  as ⟨r3, s3, f1, f2, f3, f4⟩
                rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean'⟩
                · exact ⟨f1, (g2.trans c2).trans f2, trivial, trivial, trivial, hbig⟩
                · have e0 : i2.val - 1 = clauses.«end».val := by scalar_tac
                  refine ⟨f1, (g2.trans c2).trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩,
                    ⟨by scalar_tac, by scalar_tac, ?_⟩,
                    ⟨by rw [f3]; exact MemoCorrect.grow c5 f2.2, by rw [f3]; exact c7⟩,
                    .seq [.tok pos.val, .val (.pair (some a) vn), .val (.nodes vs), .tok clauses.«end».val], ?_, ?_⟩
                  · simp only [e0, hkt, Spec.isLayoutKind]
                  · exact ev_afterV st _ _ _ _ _ _ _ _ _ hsa (lc_yes st toks src .for_if_clauses _ _ vs _ _ _ hsc
                      (fun n => by simp [SQ_tok, hk1', SQ_nil, hi2]))
                  · refine ⟨_, dictcomp_action st _ _ _ _ _ _ _ _, ?_⟩
                    rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                      (by simp only [e0, hkt, Spec.isLayoutKind])]
                    simpa only [e0] using hmean'
              · rename_i hbb1
                have hk1' := kindAt_of_not_at toks s2 clauses.«end».val .Rbrace c1.1 (fun h => hbb1 (hb1.mpr h))
                step*
                obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
                exact ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩,
                  ev_afterV st _ _ _ _ _ _ _ _ _ hsa (lc_yes st toks src .for_if_clauses _ _ vs _ _ _ hsc
                    (fun n => by simp [SQ_tok, hk1']))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lbrace ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, dictAltS, Spec.exec, Spec.execSeq, hk'])⟩

theorem dictcomp_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) (hK : SpecG st toks src .kvpair display.parse_kvpair x)
    (hC : ListSpec st toks src .for_if_clauses comprehension.parse_for_if_clauses x) :
    RawSpec st toks src .dictcomp dictcompBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .dictcomp _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (dictcomp_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hK hC))
  rw [chain_run st _ _ .dictcomp pos.val [] dictAltS
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive])
    (show (Spec.grammar st).body .dictcomp = .choice ([] ++ [dictAltS]) from rfl) n]
  rfl

theorem parse_dictcomp_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hK : ∀ c, c.val + 1 = b.val → SpecG st toks src .kvpair display.parse_kvpair c)
    (hC : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .for_if_clauses comprehension.parse_for_if_clauses c) :
    RuleSpec st toks src .dictcomp expression.parse_dictcomp b := by
  rw [parse_dictcomp_eq]
  exact desc_rule_step st toks src .dictcomp dictcompBody b
    (fun c hc => dictcomp_raw_step st toks src hr c (hK c hc) (hC c hc))

end seedbed_python.parser
