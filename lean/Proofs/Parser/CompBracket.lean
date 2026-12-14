import Proofs.Parser.ListCallee
import Proofs.Parser.ListLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def compAltS (kO kC : token.TokenKind) (N : Spec.Rule) : Spec.Peg Spec.Rule :=
  .seq [.tok kO, .ref N, .ref .for_if_clauses, .tok kC]

def compTail (mk : tree.NodeId → tree.NodeList → tree.NodeKind) (state2 : Parser) (elt : tree.NodeId)
    (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r3, state3) ← action.add_list state2 s
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 => do
    let i1 ← after + 1#usize
    action.finish state3 (mk elt val3) pos i1
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state3)

def compBody (kO kC : token.TokenKind) (fE : RuleFn) (mk : tree.NodeId → tree.NodeList → tree.NodeKind) :
    RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos kO
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← fE source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some elt =>
        let (r2, state2) ← comprehension.parse_for_if_clauses source state1 elt.«end» val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match val2 with
          | none =>
            let r3 ← no_match tree.NodeId
            ok (r3, state2)
          | some clauses =>
            let b1 ← parser.«at» state2 clauses.«end» kC
            if b1
            then compTail mk state2 elt.value clauses.value pos clauses.«end»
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

theorem parse_listcomp_eq : expression.parse_listcomp = viaDescend
    (compBody .Lsqb .Rsqb expression.parse_named_expression (fun e g => .Expr (.ListComp e g))) := by
  funext src s pos x
  unfold expression.parse_listcomp viaDescend compBody compTail
  rfl

theorem parse_setcomp_eq : expression.parse_setcomp = viaDescend
    (compBody .Lbrace .Rbrace expression.parse_named_expression (fun e g => .Expr (.SetComp e g))) := by
  funext src s pos x
  unfold expression.parse_setcomp viaDescend compBody compTail
  rfl

theorem listcomp_means (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (he : meaning l k e = some a) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.ListComp e nl), range⟩) id (.ext "ListComp" (a :: vs) (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.ListComp e nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.ListComp e nl), range⟩) k a) ids vs hm
  have he' : meaning ⟨l.nodes ++ [⟨.Expr (.ListComp e nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k e = some a :=
    meaning_le (View.Sub.push l ⟨.Expr (.ListComp e nl), range⟩) k e a he
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', he']
  rfl

theorem setcomp_means (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (he : meaning l k e = some a) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.SetComp e nl), range⟩) id (.ext "SetComp" (a :: vs) (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.SetComp e nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.SetComp e nl), range⟩) k a) ids vs hm
  have he' : meaning ⟨l.nodes ++ [⟨.Expr (.SetComp e nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k e = some a :=
    meaning_le (View.Sub.push l ⟨.Expr (.SetComp e nl), range⟩) k e a he
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', he']
  rfl

theorem comp_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks)
    (mk : tree.NodeId → tree.NodeList → tree.NodeKind) (kind : String)
    (hmean : ∀ (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
      (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat),
      id.val = l.nodes.length → slice l.lists nl.start.val nl.len.val = some ids →
      meaning l k e = some a → ids.mapM (meaning l k) = some vs →
      Means (l.push ⟨mk e nl, range⟩) id (.ext kind (a :: vs) (specSpan range)))
    (s1 : Parser) (elt : tree.NodeId) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize)
    (hg : Good toks s1) (hle : pos.val ≤ after.val) (hlt : after.val < toks.val.length)
    (a : Spec.Node) (vs : List Spec.Node) (hme : Means (viewOf s1) elt a)
    (hmv : MeansAll (viewOf s1) body.val vs) :
    compTail mk s1 elt body pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = after.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.ext kind (a :: vs) (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
          (toks.val[after.val]).range.«end»⟩))) ⦄ := by
  unfold compTail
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
    step with finish_range toks s2 (mk elt val2) pos i g1 hr (by scalar_tac) (by scalar_tac)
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
        obtain ⟨k1, hk1⟩ := hme.grow hgrow
        have hp1 : i.val - 1 = after.val := by scalar_tac
        simp only [hp1]
        refine hmean (viewOf s2) id elt val2 _ body.val a vs (max K k1) (by simpa [viewOf, treeView] using hid)
          ?_ (meaning_le_gen (View.Sub.refl _) k1 (max K k1) (Nat.le_max_right _ _) _ _ hk1)
          (hK _ (Nat.le_max_left _ _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this

theorem nd_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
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

theorem kont_ref (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat) (C : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (t : Spec.PTree Spec.Value)
    (q : Nat) :
    kont st src toks n (.ref C :: rest) acc (.ok t q) =
      (Spec.run (Spec.grammar st) src toks n [] q C).bind (kont st src toks n rest (acc ++ [t])) := by
  simp only [kont]
  rw [SQ_ref]

theorem agree_after (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N C : Spec.Rule) (p q : Nat)
    (v : Spec.Node) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsa : SpecAns st src toks N p (.matched (.node v) q))
    (h : Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] q C).bind
      (kont st src toks n rest (acc ++ [.val (.node v)]))) f Q L r) :
    Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind
      (kont st src toks n (.ref C :: rest) acc)) f Q L r :=
  agree_bind (mono_run st _ _ p N) (ev_run hsa) (by simpa only [resOf, kont_ref] using h)

theorem ev_after (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N C : Spec.Rule) (p q : Nat)
    (v : Spec.Node) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    {x : Spec.Res Spec.Value}
    (hsa : SpecAns st src toks N p (.matched (.node v) q))
    (h : Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] q C).bind
      (kont st src toks n rest (acc ++ [.val (.node v)]))) x) :
    Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind
      (kont st src toks n (.ref C :: rest) acc)) x :=
  eventually_bind (ev_run hsa) (by simpa only [resOf, kont_ref] using h)

theorem comp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (kO kC : token.TokenKind) (fE : RuleFn)
    (mk : tree.NodeId → tree.NodeList → tree.NodeKind) (kind : String)
    (hkO : ∀ k', k'.read_discriminant = kO.read_discriminant ↔ k' = kO)
    (hkC : ∀ k', k'.read_discriminant = kC.read_discriminant ↔ k' = kC)
    (hOne : kO ≠ .EndOfFile) (hlay : Spec.isLayoutKind kC = false)
    (hmean : ∀ (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
      (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat),
      id.val = l.nodes.length → slice l.lists nl.start.val nl.len.val = some ids →
      meaning l k e = some a → ids.mapM (meaning l k) = some vs →
      Means (l.push ⟨mk e nl, range⟩) id (.ext kind (a :: vs) (specSpan range)))
    (hact : ∀ (toks : List Spec.Tok) (p q a b : Nat) (e : Spec.Node) (gs : List Spec.Node),
      (Spec.grammar st).action (specSrc src) toks R p q (.alt 0 (.seq [.tok a, .val (.node e), .val (.nodes gs), .tok b])) =
        .node (.ext kind (e :: gs) (Spec.extra toks p q)))
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit R seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hE : RuleSpec st toks src N fE x)
    (hC : ListSpec st toks src .for_if_clauses comprehension.parse_for_if_clauses x) :
    AltSpec st toks src seeds pos (compBody kO kC fE mk) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (compAltS kO kC N)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold compBody
  step with at_kind_spec s pos kO hkO as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val kO ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk hOne
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (compAltS kO kC N)) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) N).bind
          (kont st (specSrc src) (specToks toks) n [.ref .for_if_clauses, .tok kC] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hE seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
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
        exact ⟨g1, g2, trivial, trivial, trivial, nd_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some elt =>
        simp only []
        obtain ⟨v, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        have hel : elt.«end».val < toks.val.length := solidEnd_lt he g4
        step with hC seeds s1 elt.«end» he (SeedsFit.later hfit (by scalar_tac)) g1 hel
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
              agree_after st _ _ _ _ _ _ _ _ _ _ hsa (lc_err st toks src _ _ _ _ hf _ _ _ _ c6)⟩
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩,
              ev_after st _ _ _ _ _ _ _ _ _ hsa (lc_none st toks src _ _ _ _ c6)⟩
          | some clauses =>
            simp only []
            obtain ⟨vs, hsc, hmc⟩ := c6
            obtain ⟨d1, d2, d3, d4⟩ := c3
            step with at_kind_spec s2 clauses.«end» kC hkC as ⟨b1, hb1⟩
            split
            · rename_i hbb1
              obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
              have hk1' := kindAt_of_at toks s2 clauses.«end».val kC c1.1 hlt1 hk1
              have hlt1' : clauses.«end».val < toks.val.length := by rw [← c1.1]; exact hlt1
              have hkt : (toks.val[clauses.«end».val]).kind = kC := by
                have := c1.1
                subst this
                exact hk1
              step with comp_tail_spec toks hr mk kind hmean s2 elt.value clauses.value pos clauses.«end» c1
                (by scalar_tac) hlt1' v vs (hmv.grow c2.2) hmc as ⟨r3, s3, f1, f2, f3, f4⟩
              rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean'⟩
              · exact ⟨f1, (g2.trans c2).trans f2, trivial, trivial, trivial, hbig⟩
              · have e0 : i2.val - 1 = clauses.«end».val := by scalar_tac
                refine ⟨f1, (g2.trans c2).trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩,
                  ⟨by scalar_tac, by scalar_tac, ?_⟩,
                  ⟨by rw [f3]; exact MemoCorrect.grow c5 f2.2, by rw [f3]; exact c7⟩,
                  .seq [.tok pos.val, .val (.node v), .val (.nodes vs), .tok clauses.«end».val], ?_, ?_⟩
                · simp only [e0, hkt, hlay]
                · exact ev_after st _ _ _ _ _ _ _ _ _ hsa (lc_yes st toks src .for_if_clauses _ _ vs _ _ _ hsc
                    (fun n => by simp [SQ_tok, hk1', SQ_nil, hi2]))
                · refine ⟨_, hact _ _ _ _ _ _ _, ?_⟩
                  rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                    (by simp only [e0, hkt, hlay])]
                  simpa only [e0] using hmean'
            · rename_i hbb1
              have hk1' := kindAt_of_not_at toks s2 clauses.«end».val kC c1.1 (fun h => hbb1 (hb1.mpr h))
              step*
              obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
              exact ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩,
                ev_after st _ _ _ _ _ _ _ _ _ hsa (lc_yes st toks src .for_if_clauses _ _ vs _ _ _ hsc
                  (fun n => by simp [SQ_tok, hk1']))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val kO ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, compAltS, Spec.exec, Spec.execSeq, hk'])⟩

theorem comp_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (R N : Spec.Rule) (kO kC : token.TokenKind) (fE : RuleFn)
    (mk : tree.NodeId → tree.NodeList → tree.NodeKind) (kind : String)
    (hkO : ∀ k', k'.read_discriminant = kO.read_discriminant ↔ k' = kO)
    (hkC : ∀ k', k'.read_discriminant = kC.read_discriminant ↔ k' = kC)
    (hOne : kO ≠ .EndOfFile) (hlay : Spec.isLayoutKind kC = false)
    (hmean : ∀ (l : View) (id e : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
      (ids : List tree.NodeId) (a : Spec.Node) (vs : List Spec.Node) (k : Nat),
      id.val = l.nodes.length → slice l.lists nl.start.val nl.len.val = some ids →
      meaning l k e = some a → ids.mapM (meaning l k) = some vs →
      Means (l.push ⟨mk e nl, range⟩) id (.ext kind (a :: vs) (specSpan range)))
    (hact : ∀ (toks : List Spec.Tok) (p q a b : Nat) (e : Spec.Node) (gs : List Spec.Node),
      (Spec.grammar st).action (specSrc src) toks R p q (.alt 0 (.seq [.tok a, .val (.node e), .val (.nodes gs), .tok b])) =
        .node (.ext kind (e :: gs) (Spec.extra toks p q)))
    (hleft : (Spec.grammar st).leftRec R = false)
    (hbody : (Spec.grammar st).body R = .choice ([] ++ [compAltS kO kC N]))
    (x : Usize) (hE : RuleSpec st toks src N fE x)
    (hC : ListSpec st toks src .for_if_clauses comprehension.parse_for_if_clauses x) :
    RawSpec st toks src R (compBody kO kC fE mk) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds R _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (comp_alt st toks src seeds R N kO kC fE mk kind hkO hkC hOne hlay hmean hact pos x _ (by scalar_tac)
        hfit he hp hr hE hC))
  rw [chain_run st _ _ R pos.val [] (compAltS kO kC N) hleft hbody n]
  rfl

theorem listcomp_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (e : Spec.Node)
    (gs : List Spec.Node) :
    (Spec.grammar st).action src toks .listcomp p q (.alt 0 (.seq [.tok a, .val (.node e), .val (.nodes gs), .tok b])) =
      .node (.ext "ListComp" (e :: gs) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comprehensionBracketAction]

theorem setcomp_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (e : Spec.Node)
    (gs : List Spec.Node) :
    (Spec.grammar st).action src toks .setcomp p q (.alt 0 (.seq [.tok a, .val (.node e), .val (.nodes gs), .tok b])) =
      .node (.ext "SetComp" (e :: gs) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.comprehensionBracketAction]

theorem parse_listcomp_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .named_expression expression.parse_named_expression c)
    (hC : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .for_if_clauses comprehension.parse_for_if_clauses c) :
    RuleSpec st toks src .listcomp expression.parse_listcomp b := by
  rw [parse_listcomp_eq]
  exact desc_rule_step st toks src .listcomp _ b (fun c hc =>
    comp_raw_step st toks src hr .listcomp .named_expression .Lsqb .Rsqb _ _ "ListComp"
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) (by simp [Spec.isLayoutKind])
      listcomp_means (listcomp_action st)
      (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]) rfl c
      (hE c hc) (hC c hc))

theorem parse_setcomp_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .named_expression expression.parse_named_expression c)
    (hC : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .for_if_clauses comprehension.parse_for_if_clauses c) :
    RuleSpec st toks src .setcomp expression.parse_setcomp b := by
  rw [parse_setcomp_eq]
  exact desc_rule_step st toks src .setcomp _ b (fun c hc =>
    comp_raw_step st toks src hr .setcomp .named_expression .Lbrace .Rbrace _ _ "SetComp"
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) (by simp [Spec.isLayoutKind])
      setcomp_means (setcomp_action st)
      (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]) rfl c
      (hE c hc) (hC c hc))

end seedbed_python.parser
