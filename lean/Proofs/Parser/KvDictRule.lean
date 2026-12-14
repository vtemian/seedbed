import Proofs.Parser.KvDict
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem lco_errG (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : AgreesG (T := KvsT) st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref N) :: rest) acc q) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o => exact opt_ref_error st _ _ N rest acc q (ev_run a)
  | TooDeep o =>
    exact opt_ref_none st _ _ N rest acc q f (run_none_of_parseRule (parseRule_none_le st _ _ hf a))
  | TooLarge => exact a


def dictBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Lbrace
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← display.parse_double_starred_kvpairs source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (keys, values, «end») ←
        match val1 with
        | none => ok (alloc.vec.Vec.new (Option tree.NodeId), alloc.vec.Vec.new tree.NodeId, i)
        | some hit => let (v, v1) := hit.value
                      ok (v, v1, hit.«end»)
      let b1 ← parser.«at» state1 «end» token.TokenKind.Rbrace
      if b1
      then dictTail state1 keys values pos «end»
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

theorem parse_dict_eq : expression.parse_dict = viaDescend dictBody := by
  funext src s pos x
  unfold expression.parse_dict viaDescend dictBody dictTail
  rfl

def dictAlt : Spec.Peg Spec.Rule := .seq [.tok .Lbrace, .opt (.ref .double_starred_kvpairs), .tok .Rbrace]

theorem dict_body (st : Spec.Stubs) : (Spec.grammar st).body .dict = .choice ([] ++ [dictAlt]) := rfl

theorem dict_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .dict = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem dictActionSome (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat)
    (ks : List (Option Spec.Node)) (vs : List Spec.Node) :
    (Spec.grammar st).action src toks .dict p q (.alt 0 (.seq [.tok a, .opt (some (.val (.pairs ks vs))), .tok b])) =
      .node (.dict ks vs (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.dictAction]

theorem dictActionNone (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) :
    (Spec.grammar st).action src toks .dict p q (.alt 0 (.seq [.tok a, .opt none, .tok b])) =
      .node (.dict [] [] (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.dictAction]

theorem dict_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .dict seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hD : SpecG st toks src .double_starred_kvpairs display.parse_double_starred_kvpairs x) :
    AltSpec st toks src seeds pos dictBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n dictAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dict pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold dictBody
  step with at_kind_spec s pos .Lbrace (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lbrace ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n dictAlt) = fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref .double_starred_kvpairs), .tok .Rbrace]
          [.tok pos.val] (pos.val + 1) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte, List.nil_append]
    rw [hF]
    step with hD seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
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
        exact ⟨g1, g2, trivial, trivial, trivial, lco_errG st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step with at_kind_spec s1 i .Rbrace
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 i.val .Rbrace g1.1 hlt1 hk1
          have hlt1' : i.val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hk1'' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Rbrace := by rw [← hi']; exact hk1'
          have hkt : (toks.val[i.val]).kind = .Rbrace := by
            have := g1.1
            subst this
            exact hk1
          step with dict_tail_spec toks hr s1 (alloc.vec.Vec.new (Option tree.NodeId)) (alloc.vec.Vec.new tree.NodeId) pos i g1 (by scalar_tac) hlt1' [] []
            (MeansOAll.nil _) (MeansAll.nil _) as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
          · have e0 : i2.val - 1 = i.val := by scalar_tac
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .opt none, .tok i.val], ?_, ?_⟩
            · simp only [e0, hkt, Spec.isLayoutKind]
            · exact opt_ref_fail st _ _ .double_starred_kvpairs [.tok .Rbrace] [.tok pos.val] (pos.val + 1)
                (ev_run g6) (eventually_const (fun n => by simp [SQ_tok, hk1'', SQ_nil, hi', hi2]))
            · refine ⟨_, dictActionNone st _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                (by simp only [e0, hkt, Spec.isLayoutKind])]
              simpa only [e0] using hmean
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 i.val .Rbrace g1.1 (fun h => hbb1 (hb1.mpr h))
          have hk1'' : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .Rbrace := by rw [← hi']; exact hk1'
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, by
            exact opt_ref_fail st _ _ .double_starred_kvpairs [.tok .Rbrace] [.tok pos.val] (pos.val + 1)
              (ev_run g6) (eventually_const (fun n => by simp [SQ_tok, hk1'']))⟩
      | some inner =>
        obtain ⟨⟨kk, vv0⟩, iend⟩ := inner
        simp only []
        obtain ⟨vv, hsa, ks, vs, rfl, hmk, hmv⟩ := g6
        obtain ⟨h31, h32, h33, h34⟩ := g3
        step with at_kind_spec s1 iend .Rbrace
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 iend.val .Rbrace g1.1 hlt1 hk1
          have hlt1' : iend.val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[iend.val]).kind = .Rbrace := by
            have := g1.1
            subst this
            exact hk1
          step with dict_tail_spec toks hr s1 kk vv0 pos iend g1 (by scalar_tac) hlt1' ks vs hmk hmv
            as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
          · have e0 : i2.val - 1 = iend.val := by scalar_tac
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .opt (some (.val (.pairs ks vs))), .tok iend.val], ?_, ?_⟩
            · simp only [e0, hkt, Spec.isLayoutKind]
            · exact opt_ref_ok st _ _ .double_starred_kvpairs [.tok .Rbrace] [.tok pos.val] (pos.val + 1)
                iend.val _ (ev_run hsa)
                (eventually_const (fun n => by simp [SQ_tok, hk1', SQ_nil, hi2]))
            · refine ⟨_, dictActionSome st _ _ _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                (by simp only [e0, hkt, Spec.isLayoutKind])]
              simpa only [e0] using hmean
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 iend.val .Rbrace g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, by
            exact opt_ref_ok st _ _ .double_starred_kvpairs [.tok .Rbrace] [.tok pos.val] (pos.val + 1)
              iend.val _ (ev_run hsa) (eventually_const (fun n => by simp [SQ_tok, hk1']))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lbrace ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, dictAlt, Spec.exec, Spec.execSeq, hk'])⟩


theorem dict_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hD : SpecG st toks src .double_starred_kvpairs display.parse_double_starred_kvpairs x) :
    RawSpec st toks src .dict dictBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .dict _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (dict_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hD))
  rw [chain_run st _ _ .dict pos.val [] dictAlt (dict_not_leftRec st) (dict_body st) n]
  rfl

theorem parse_dict_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hD : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .double_starred_kvpairs display.parse_double_starred_kvpairs c) :
    RuleSpec st toks src .dict expression.parse_dict b := by
  rw [parse_dict_eq]
  exact desc_rule_step st toks src .dict dictBody b
    (fun c hc => dict_raw_step st toks src hr c (hD c hc))

end seedbed_python.parser
