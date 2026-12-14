import Proofs.Parser.StarTwsaLook
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def attrTail2 (ctx : tree.ExprContext) : Hit tree.NodeId → RuleFn := fun value src state1 pos budget => do
  let b ← parser.«at» state1 value.«end» token.TokenKind.Dot
  if b
  then
    let i ← value.«end» + 1#usize
    let b1 ← parser.«at» state1 i token.TokenKind.Name
    if b1
    then
      let i1 ← value.«end» + 2#usize
      let (r1, state2) ← target.followed_by_lookahead src state1 i1 budget
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        if val1
        then
          let r2 ← no_match tree.NodeId
          ok (r2, state2)
        else
          let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token) state2.tokens i
          action.finish state2 (tree.NodeKind.Expr (tree.Expr.Attribute value.value t.range ctx)) pos i1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r2, state2)
    else
      let r1 ← no_match tree.NodeId
      ok (r1, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state1)

def attrBody (ctx : tree.ExprContext) : RuleFn := refThen target.parse_t_primary (attrTail2 ctx)

theorem attribute_eq' (ctx : tree.ExprContext) (src : Slice U8) (s : Parser) (pos x : Usize) :
    target.attribute_target src s pos x ctx = attrBody ctx src s pos x := by
  unfold target.attribute_target attrBody refThen attrTail2
  rfl

def attrAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .t_primary, .tok .Dot, .tok .Name, .notAhead (.ref .t_lookahead)]

theorem attrActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q k i : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .target_with_star_atom p q
      (.alt 0 (.seq [.val (.node a), .tok k, .tok i, .empty])) =
      .node (.attribute a (Spec.tokSpan toks i) .Store (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.targetWithStarAtomAction]

theorem attr_tail2_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (he : EndsEof toks) (hr : Room toks) (hf : f ≤ x.val / 2)
    (hL : LookaheadSpec st toks src x) (ctx : tree.ExprContext) (R : Spec.Rule)
    (hAct : ∀ (tk : List Spec.Tok) (p q k i : Nat) (a : Spec.Node),
      (Spec.grammar st).action (specSrc src) tk R p q
        (.alt 0 (.seq [.val (.node a), .tok k, .tok i, .empty])) =
        .node (.attribute a (Spec.tokSpan tk i) ctx (Spec.extra tk p q))) :
    Tail2 st toks src seeds pos x [.tok .Dot, .tok .Name, .notAhead (.ref .t_lookahead)] (attrTail2 ctx) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro hlater s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have ht := hg.1
  unfold attrTail2
  step with at_kind_spec s left.«end» .Dot
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s left.«end».val .Dot ht hlt hk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
      have hk2' := kindAt_of_at toks s i.val .Name ht hlt2 hk2
      have hiq : i.val = left.«end».val + 1 := by scalar_tac
      step as ⟨i1, hi1⟩
      have h1q : i1.val = left.«end».val + 1 + 1 := by scalar_tac
      have hlt2' : i.val < toks.val.length := by rw [← ht]; exact hlt2
      have hnext := next_lt_at he ht hlt2 hk2 (by simp)
      have hi1lt : i1.val < toks.val.length := by scalar_tac
      have hF : ∀ n, SQ st (specSrc src) (specToks toks) n [.tok .Dot, .tok .Name, .notAhead (.ref .t_lookahead)]
          [.val (.node lv)] left.«end».val =
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i1.val .t_lookahead).bind
            (lookK (.seq [.val (.node lv), .tok left.«end».val, .tok (left.«end».val + 1), .empty]) i1.val) := by
        intro n
        rw [hiq] at hk2'
        simp only [SQ_tok, hk', hk2', ↓reduceIte, SQ_nlook, h1q, List.cons_append, List.nil_append]
      have hfun : (fun n => SQ st (specSrc src) (specToks toks) n
          [.tok .Dot, .tok .Name, .notAhead (.ref .t_lookahead)] [.val (.node lv)] left.«end».val) = fun n =>
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i1.val .t_lookahead).bind
            (lookK (.seq [.val (.node lv), .tok left.«end».val, .tok (left.«end».val + 1), .empty]) i1.val) :=
        funext hF
      rw [hfun]
      step with followed_spec st toks src x hL seeds s i1 he (hlater _ _ (by scalar_tac)) hg hi1lt hml hm hms
        as ⟨r1, s1, g1, g2, g5, g6, g7⟩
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
          exact ⟨g1, g2, trivial, trivial, trivial, lk_err st toks src _ _ _ hf _ _ _ _ g6⟩
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | true =>
          simp only [↓reduceIte]
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          obtain ⟨w', q2, hsa⟩ := g6
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lk_some st toks src _ _ _ _ _ _ hsa⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt2s : i.val < s1.tokens.val.length := by rw [g1.1]; exact hlt2'
          step as ⟨t, htt⟩
          have hlt' : pos.val < i1.val := by scalar_tac
          have hle : i1.val ≤ toks.val.length := by scalar_tac
          step with finish_range toks s1 (.Expr (.Attribute left.value t.range ctx)) pos i1 g1 hr hlt' hle
            as ⟨r3, s3, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
          · have hi1' : i1.val - 1 = i.val := by scalar_tac
            have hkn : (toks.val[i.val]'(by rw [← ht]; exact hlt2)).kind = .Name := by
              simp only [← ht]; exact hk2
            have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
              simp only [hi1']
              rw [hkn]
              rfl
            have htr : t.range = (toks.val[i.val]'(by rw [← ht]; exact hlt2)).range := by
              rw [htt]; simp only [g1.1]
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
              ⟨by scalar_tac, hel, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.val (.node lv), .tok left.«end».val, .tok (left.«end».val + 1), .empty],
              lk_none st toks src _ _ _ _ g6, ⟨.attribute lv (Spec.tokSpan (specToks toks) (left.«end».val + 1))
                ctx (Spec.extra (specToks toks) pos.val i1.val), hAct _ _ _ _ _ _, ?_⟩⟩
            rw [extra_range toks pos.val i1.val hpl hel (by scalar_tac) hs2, ← hiq,
              tokspan_eq toks i.val hlt2', hn]
            rw [← htr]
            exact attribute_ctx_means ctx (viewOf s1) _ _ _ _ _ hid (hmv.grow g2.2)
    · rename_i hb2
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      have hn2 : Spec.kindAt (specToks toks) (left.«end».val + 1) ≠ some .Name := by
        rw [← hi]
        exact kindAt_of_not_at toks s _ _ ht (fun h => hb2 (hbb2.mpr h))
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp only [SQ_tok, hk', hn2, ↓reduceIte])⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) left.«end».val ≠ some .Dot :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hn1, ↓reduceIte])⟩

end seedbed_python.parser
