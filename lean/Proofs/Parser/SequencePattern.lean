import Proofs.Parser.OpenSequencePattern
import Proofs.Parser.ListRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem seq_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl.start.val nl.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Pattern (.MatchSequence nl), range⟩) id (.matchSequence vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Pattern (.MatchSequence nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Pattern (.MatchSequence nl), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

def seqTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 => do
    let i1 ← after + 1#usize
    action.finish state2 (tree.NodeKind.Pattern (tree.Pattern.MatchSequence val2)) pos i1
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

theorem seq_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) (hg : Good toks s1)
    (hle : pos.val ≤ after.val) (hlt : after.val < toks.val.length) (vs : List Spec.Node)
    (hmv : MeansAll (viewOf s1) body.val vs) :
    seqTail s1 body pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = after.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchSequence vs (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
          (toks.val[after.val]).range.«end»⟩))) ⦄ := by
  unfold seqTail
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
    step with finish_range toks s2 (.Pattern (.MatchSequence val2)) pos i g1 hr (by scalar_tac) (by scalar_tac)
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
        refine seq_means (viewOf s2) id val2 _ body.val vs K (by simpa [viewOf, treeView] using hid)
          ?_ (hK K (Nat.le_refl _))
        rw [e2]
        simp only [st2, ln2, vec_deref_length]
        have := slice_append (viewOf s1).lists body.val
        simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this




def seqBody (o c : token.TokenKind) (fN : ListFn) : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos o
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← fN source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (items, «end») ←
        match val1 with
        | none => ok (alloc.vec.Vec.new tree.NodeId, i)
        | some hit => ok (hit.value, hit.«end»)
      let b1 ← parser.«at» state1 «end» c
      if b1
      then seqTail state1 items pos «end»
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


def seqAlt (o c : token.TokenKind) (N : Spec.Rule) : Spec.Peg Spec.Rule := .seq [.tok o, .opt (.ref N), .tok c]

theorem seqActionSome (st : Spec.Stubs) (ai : Nat) (toks : List Spec.Tok) (p q a b : Nat) (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .sequence_pattern p q (.alt ai (.seq [.tok a, .opt (some (.val (.nodes ns))), .tok b])) =
      .node (.matchSequence ns (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.sequencePatternAction]

theorem seqActionNone (st : Spec.Stubs) (ai : Nat) (toks : List Spec.Tok) (p q a b : Nat) :
    (Spec.grammar st).action src toks .sequence_pattern p q (.alt ai (.seq [.tok a, .opt none, .tok b])) =
      .node (.matchSequence [] (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.sequencePatternAction]

theorem seq_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (o c : token.TokenKind) (ho : ∀ k', k'.read_discriminant = o.read_discriminant ↔ k' = o)
    (hc : ∀ k', k'.read_discriminant = c.read_discriminant ↔ k' = c) (hcl : Spec.isLayoutKind c = false) (hoe : o ≠ token.TokenKind.EndOfFile)
    (N : Spec.Rule) (fN : ListFn) (ai : Nat)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .sequence_pattern seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hL : ListSpec st toks src N fN x) :
    AltSpec st toks src seeds pos (seqBody o c fN) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (seqAlt o c N)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .sequence_pattern pos.val nodes (.alt ai t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold seqBody
  step with at_kind_spec s pos o ho
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val o ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk hoe
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (seqAlt o c N)) = fun n =>
        SQ st (specSrc src) (specToks toks) n [.opt (.ref N), .tok c]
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
        step with at_kind_spec s1 i c
          hc as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 i.val c g1.1 hlt1 hk1
          have hlt1' : i.val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hk1'' : Spec.kindAt (specToks toks) (pos.val + 1) = some c := by rw [← hi']; exact hk1'
          have hkt : (toks.val[i.val]).kind = c := by
            have := g1.1
            subst this
            exact hk1
          step with seq_tail_spec toks hr s1 (alloc.vec.Vec.new tree.NodeId) pos i g1 (by scalar_tac) hlt1' []
            (MeansAll.nil _) as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
          · have e0 : i2.val - 1 = i.val := by scalar_tac
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .opt none, .tok i.val], ?_, ?_⟩
            · simp only [e0, hkt, hcl]
            · exact opt_ref_fail st _ _ N [.tok c] [.tok pos.val] (pos.val + 1)
                (ev_run g6) (eventually_const (fun n => by simp [SQ_tok, hk1'', SQ_nil, hi', hi2]))
            · refine ⟨_, seqActionNone st ai _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                (by simp only [e0, hkt, hcl])]
              simpa only [e0] using hmean
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 i.val c g1.1 (fun h => hbb1 (hb1.mpr h))
          have hk1'' : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some c := by rw [← hi']; exact hk1'
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, by
            exact opt_ref_fail st _ _ N [.tok c] [.tok pos.val] (pos.val + 1)
              (ev_run g6) (eventually_const (fun n => by simp [SQ_tok, hk1'']))⟩
      | some inner =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33, h34⟩ := g3
        step with at_kind_spec s1 inner.«end» c
          hc as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 inner.«end».val c g1.1 hlt1 hk1
          have hlt1' : inner.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[inner.«end».val]).kind = c := by
            have := g1.1
            subst this
            exact hk1
          step with seq_tail_spec toks hr s1 inner.value pos inner.«end» g1 (by scalar_tac) hlt1' vs hmv
            as ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i2, rfl, hi2, hid, hmean⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hbig⟩
          · have e0 : i2.val - 1 = inner.«end».val := by scalar_tac
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .opt (some (.val (.nodes vs))), .tok inner.«end».val], ?_, ?_⟩
            · simp only [e0, hkt, hcl]
            · exact opt_ref_ok st _ _ N [.tok c] [.tok pos.val] (pos.val + 1)
                inner.«end».val _ (ev_run hsa)
                (eventually_const (fun n => by simp [SQ_tok, hk1', SQ_nil, hi2]))
            · refine ⟨_, seqActionSome st ai _ _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val i2.val hp (by scalar_tac) (by scalar_tac)
                (by simp only [e0, hkt, hcl])]
              simpa only [e0] using hmean
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val c g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, by
            exact opt_ref_ok st _ _ N [.tok c] [.tok pos.val] (pos.val + 1)
              inner.«end».val _ (ev_run hsa) (eventually_const (fun n => by simp [SQ_tok, hk1']))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val o ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, seqAlt, Spec.exec, Spec.execSeq, hk'])⟩


def seqPatternBody : RuleFn :=
  orElse (seqBody .Lsqb .Rsqb pattern.parse_maybe_sequence_pattern)
    (seqBody .Lpar .Rpar pattern.parse_open_sequence_pattern)

theorem parse_sequence_pattern_eq :
    pattern.parse_sequence_pattern = viaDescend seqPatternBody := by
  funext src s pos x
  unfold pattern.parse_sequence_pattern viaDescend seqPatternBody orElse seqBody seqTail
    pattern.bracket_sequence pattern.parenthesized_sequence
  rfl

theorem sequence_pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .sequence_pattern =
    .choice ([seqAlt .Lsqb .Rsqb .maybe_sequence_pattern] ++ [seqAlt .Lpar .Rpar .open_sequence_pattern]) := rfl

theorem sequence_pattern_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .sequence_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem sequence_pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hM : ListSpec st toks src .maybe_sequence_pattern pattern.parse_maybe_sequence_pattern x)
    (hO : ListSpec st toks src .open_sequence_pattern pattern.parse_open_sequence_pattern x) :
    RawSpec st toks src .sequence_pattern seqPatternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold seqPatternBody
  refine raw_of_alt st toks src seeds .sequence_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (seqAlt .Lsqb .Rsqb .maybe_sequence_pattern))
      (seq_alt st toks src seeds .Lsqb .Rsqb (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
        (by simp) .maybe_sequence_pattern _ 0 pos x _ (by scalar_tac) hfit he hp hr hM)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (seq_alt st toks src seeds .Lpar .Rpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp [Spec.isLayoutKind])
          (by simp) .open_sequence_pattern _ 1 pos x _ (by scalar_tac) hfit he hp hr hO)))
  rw [chain_run st _ _ .sequence_pattern pos.val [seqAlt .Lsqb .Rsqb .maybe_sequence_pattern]
    (seqAlt .Lpar .Rpar .open_sequence_pattern) (sequence_pattern_not_leftRec st) (sequence_pattern_body st) n]
  rfl

theorem parse_sequence_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hM : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .maybe_sequence_pattern pattern.parse_maybe_sequence_pattern c)
    (hO : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .open_sequence_pattern pattern.parse_open_sequence_pattern c) :
    RuleSpec st toks src .sequence_pattern pattern.parse_sequence_pattern b := by
  rw [parse_sequence_pattern_eq]
  exact desc_rule_step st toks src .sequence_pattern seqPatternBody b
    (fun c hc => sequence_pattern_raw_step st toks src hr c (hM c hc) (hO c hc))

end seedbed_python.parser
