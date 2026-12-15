import Proofs.Parser.MatchStmtRestSpec
import Proofs.Parser.SubjectExprStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def matchAlt : Spec.Peg Spec.Rule :=
  .seq (.soft (Spec.Body.word "match") :: .ref .subject_expr :: matchItems)

def matchBody : RuleFn := fun source state pos val => do
  let s ← lift (Array.to_slice (Array.make 5#usize [ 109#u8, 97#u8, 116#u8, 99#u8, 104#u8 ]))
  let b ← at_soft_keyword source state pos s
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← pattern.parse_subject_expr source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some subject => matchRestM source state1 val pos subject
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else do
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_match_stmt_eq : pattern.parse_match_stmt = viaDescend matchBody := by
  funext src s pos x
  unfold pattern.parse_match_stmt viaDescend matchBody matchRestM
  rfl

theorem match_body (st : Spec.Stubs) : (Spec.grammar st).body .match_stmt =
    .choice ([] ++ [matchAlt]) := rfl

theorem match_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .match_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem match_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .match_stmt seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .subject_expr pattern.parse_subject_expr x)
    (hC : StmtSpec st toks src .case_block pattern.parse_case_block x) :
    AltSpecS st toks src seeds pos matchBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n matchAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .match_stmt pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold matchBody
  step as ⟨w, hw⟩
  step with at_soft_keyword_iff toks src s pos w hg as ⟨b, hb⟩
  have hw' : w.val.map (fun u => u.val) = Spec.Body.word "match" := by
    rw [hw]
    simp [Array.to_slice, Spec.Body.word]
  rw [hw'] at hb
  split
  · rename_i hbt
    have hsoft := hb.mp hbt
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hilt : i.val < toks.val.length := by
      rw [hi']
      exact soft_next_lt toks src he pos.val _ hsoft
    step with hS seeds s i he (SeedsFit.later hfit (by scalar_tac)) hg hilt hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi'] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial,
          lift_soft st _ _ _ _ _ _ _ hsoft (exit_ref st _ _ _ _ _ _
            (agree_err_run st _ _ .subject_expr _ _ _ hf _ (Q := fun _ _ => True) e
              (by simpa using g6)) (by simp [resErr]))⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          lift_soft st _ _ _ _ _ _ _ hsoft (exit_ref st _ _ _ _ _ _
            (agree_none_run st _ _ .subject_expr _ _ _ (Q := fun _ _ => True)
              (agrees_fuel_le st _ _ .subject_expr _ _ hf _ g6))
            (by simp))⟩
      | some subject =>
        simp only []
        obtain ⟨sv, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        step with match_rest st toks src seeds hr he x f hf pos subject (by scalar_tac) hfit hC sv s1 g1
          (by rw [g2.1]; exact hml) g5 g7 hmv as ⟨r3, s3, tt⟩
        obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tt
        exact ⟨t1, g2.trans t2, t3, t4, t5, lift_soft st _ _ _ _ _ _ _ hsoft
          (lift_ref st _ _ _ _ _ _ _ _ _ (ev_run hsa) t6)⟩
  · rename_i hbt
    have hsoft : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "match") = false := by
      cases h : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "match")
      · rfl
      · exact absurd (hb.mpr h) hbt
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [matchAlt, matchItems, cx_seq, SQ_soft, hsoft])⟩

theorem match_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .subject_expr pattern.parse_subject_expr x)
    (hC : StmtSpec st toks src .case_block pattern.parse_case_block x) :
    RawSpecS st toks src .match_stmt matchBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .match_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specS st toks src seeds pos x _ _ _ 0 _
      (match_alt st toks src seeds hr pos x _ (by scalar_tac) hfit he hp hS hC))
  rw [chain_run st _ _ .match_stmt pos.val [] matchAlt (match_not_leftRec st) (match_body st) n]
  rfl

theorem parse_match_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .subject_expr pattern.parse_subject_expr c)
    (hC : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .case_block pattern.parse_case_block c) :
    StmtSpec st toks src .match_stmt pattern.parse_match_stmt b := by
  rw [parse_match_stmt_eq]
  exact desc_stmt_step st toks src .match_stmt matchBody b
    (fun c hc => match_raw_step st toks src hr c (hS c hc) (hC c hc))

end seedbed_python.parser
