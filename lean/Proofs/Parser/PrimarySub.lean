import Proofs.Parser.PrimaryCalls
import Proofs.Parser.Optional
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def subTail : Hit tree.NodeId → RuleFn := fun value src s1 pos x => do
  let b ← parser.«at» s1 value.«end» token.TokenKind.Lsqb
  if b
  then
    let i ← value.«end» + 1#usize
    let (r1, state2) ← expression.parse_slices src s1 i x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← parser.no_match tree.NodeId
        ok (r2, state2)
      | some slice =>
        let b1 ← parser.«at» state2 slice.«end» token.TokenKind.Rsqb
        if b1
        then
          let i1 ← slice.«end» + 1#usize
          parser.action.finish state2 (tree.NodeKind.Expr (tree.Expr.Subscript value.value
            slice.value tree.ExprContext.Load)) pos i1
        else
          let r2 ← parser.no_match tree.NodeId
          ok (r2, state2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state2)
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, s1)

theorem subscript_eq : expression.subscript = seedThen .Primary subTail := by
  funext src s pos x
  unfold expression.subscript seedThen subTail
  rw [parse_primary_eq]
  rfl

theorem action_sub (st : Spec.Stubs) (toks : List Spec.Tok) (p q k1 k2 : Nat) (a b : Spec.Node) :
    (Spec.grammar st).action src toks .primary p q (.alt 3 (.seq [.val (.node a), .tok k1, .val (.node b), .tok k2])) =
      .node (.subscript a b .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.primaryAction]

theorem sub_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hr : Room toks)
    (hS : RuleSpec st toks src .slices expression.parse_slices x) :
    TailSpec st toks src seeds pos x [.tok .Lsqb, .ref .slices, .tok .Rsqb] subTail f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 3 t) hit) := by
  intro hfq s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have ht := hg.1
  unfold subTail
  step with at_kind_spec s left.«end» .Lsqb
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s left.«end».val .Lsqb ht hlt hk
    step as ⟨i, hi⟩
    have hip : i.val < toks.val.length := by
      have := next_lt_at he ht hlt hk (by simp)
      scalar_tac
    step with hS seeds s i he (hfq .slices i.val (by scalar_tac)) hg hip hml hm hms as
      ⟨r1, s2, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    have hev0 := agree_of_agrees (agrees_fuel_le st _ _ .slices _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
    rw [hi] at hev0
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
        cases e <;> exact lift_tok st _ _ .Lsqb _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hev0 (by simp [resErr]))
    | Continue val1 =>
      simp only [unbranch] at hcf
      subst hcf
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          lift_tok st _ _ .Lsqb _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hev0 (by simp))⟩
      | some sl =>
        simp only []
        obtain ⟨sv, hsa, hsm⟩ := g6
        have hev := ev_run hsa
        rw [hi] at hev
        obtain ⟨g31, g32, g33⟩ := g3
        have ht2 := g1.1
        step with at_kind_spec s2 sl.«end» .Rsqb
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
          have hk2' := kindAt_of_at toks s2 sl.«end».val .Rsqb ht2 hlt2 hk2
          step as ⟨i1, hi1⟩
          have hlt2' : sl.«end».val < toks.val.length := by rw [← ht2]; exact hlt2
          have hlt' : pos.val < i1.val := by scalar_tac
          have hle : i1.val ≤ toks.val.length := by scalar_tac
          step with finish_range toks s2 (.Expr (.Subscript left.value sl.value .Load)) pos i1 g1 hr hlt' hle
            as ⟨r3, s3, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
          · have hi1' : i1.val - 1 = sl.«end».val := by scalar_tac
            have hkn : (toks.val[sl.«end».val]'hlt2').kind = .Rsqb := by
              simp only [← ht2]; exact hk2
            have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
              simp only [hi1']
              rw [hkn]
              rfl
            have hsub := g2.2
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
              ⟨by scalar_tac, hel, hs2⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.val (.node lv), .tok left.«end».val, .val (.node sv), .tok sl.«end».val],
              lift_tok_ev st _ _ .Lsqb _ _ _ hk'
                (lift_ref_tok_ev st _ _ .slices .Rsqb [] _ _ _ _ hev hk2' (eventually_const (fun n => by
                  simp only [SQ_nil, hi1]; rfl))),
              ⟨.subscript lv sv .Load (Spec.extra (specToks toks) pos.val i1.val),
                action_sub st _ _ _ _ _ _ _, ?_⟩⟩
            rw [extra_range toks pos.val i1.val hpl hel (by scalar_tac) hs2, hn]
            exact subscript_means (viewOf s2) _ _ _ _ _ _ hid (hmv.grow hsub) hsm
        · rename_i hb2
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_tok_ev st _ _ .Lsqb _ _ _ hk'
            (lift_ref_no st _ _ .slices .Rsqb [] _ _ _ _ hev
              (kindAt_of_not_at toks s2 _ _ ht2 (fun h => hb2 (hbb2.mpr h))))⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) left.«end».val ≠ some .Lsqb :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hn1, ↓reduceIte])⟩

end seedbed_python.parser
