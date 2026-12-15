import Proofs.Parser.MatchCaseTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def caseAlt : Spec.Peg Spec.Rule :=
  .seq [.soft (Spec.Body.word "case"), .ref .patterns, .opt (.ref .guard), .tok .Colon, .ref .block]

def caseBody : RuleFn := fun source state pos val => do
  let s ← lift (Array.to_slice (Array.make 4#usize [ 99#u8, 97#u8, 115#u8, 101#u8 ]))
  let b ← at_soft_keyword source state pos s
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← pattern.parse_patterns source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some pat => do
        let (r2, state2) ← pattern.parse_guard source state1 pat.«end» val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 => do
          let (guard, after) ←
            match val2 with
            | none => ok (none, pat.«end»)
            | some hit => ok (some hit.value, hit.«end»)
          caseTailM source state2 val pos pat.value guard after
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
          ok (r3, state2)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else do
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_case_block_eq : pattern.parse_case_block = viaDescend caseBody := by
  funext src s pos x
  unfold pattern.parse_case_block viaDescend caseBody caseTailM
  rfl

theorem case_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q a b : Nat)
    (pv : Spec.Node) (bs : List Spec.Node) :
    (Spec.grammar st).action src toks .case_block p q
      (.alt 0 (.seq [.tok a, .val (.node pv), .opt none, .tok b, .val (.nodes bs)])) =
        .node (.matchCase pv none bs (Spec.extra toks p q)) ∧
    ∀ g, (Spec.grammar st).action src toks .case_block p q
      (.alt 0 (.seq [.tok a, .val (.node pv), .opt (some (.val (.node g))), .tok b, .val (.nodes bs)])) =
        .node (.matchCase pv (some g) bs (Spec.extra toks p q)) := by
  refine ⟨?_, fun g => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.caseBlockAction]

theorem case_body (st : Spec.Stubs) : (Spec.grammar st).body .case_block =
    .choice ([] ++ [caseAlt]) := rfl

theorem case_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .case_block = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem case_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .case_block seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hP : RuleSpec st toks src .patterns pattern.parse_patterns x)
    (hG : RuleSpec st toks src .guard pattern.parse_guard x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    AltSpecS st toks src seeds pos caseBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n caseAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .case_block pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold caseBody
  step as ⟨w, hw⟩
  step with at_soft_keyword_iff toks src s pos w hg as ⟨b, hb⟩
  have hw' : w.val.map (fun u => u.val) = Spec.Body.word "case" := by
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
    step with hP seeds s i he (SeedsFit.later hfit (by scalar_tac)) hg hilt hml hm hms as ⟨r1, s1, h1⟩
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
            (agree_err_run st _ _ .patterns _ _ _ hf _ (Q := fun _ _ => True) e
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
            (agree_none_run st _ _ .patterns _ _ _ (Q := fun _ _ => True) (agrees_fuel_le st _ _ .patterns _ _ hf _ g6))
            (by simp))⟩
      | some pat =>
        simp only []
        obtain ⟨pv, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        have hlt2 : pat.«end».val < toks.val.length := lt_of_solid he g4 h32
        step with hG seeds s1 pat.«end» he (SeedsFit.later hfit (by scalar_tac)) g1 hlt2
          (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, k1⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := k1
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            refine ⟨a1, g2.trans a2, trivial, trivial, trivial, ?_⟩
            refine lift_soft st _ _ _ _ _ _ _ hsoft (lift_ref st _ _ _ _ _ _ _ _ _ (ev_run hsa) ?_)
            exact olc_err_agrees st toks src _ _ _ _ hf _ _ _ _ a6
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          have hmv' : Means (viewOf s2) pat.value pv := hmv.grow a2.2
          cases val2 with
          | none =>
            simp only [bind_ok]
            step with case_tail st toks src seeds hr he x f hf pos pat.«end» (by scalar_tac) hfit hB
              pat.value none pv none [.tok pos.val, .val (.node pv), .opt none]
              (fun q a bs => (case_actions st (specSrc src) (specToks toks) pos.val q pos.val a pv bs).1)
              s2 a1 (by rw [a2.1, g2.1]; exact hml) a5 a7 hmv' trivial
              as ⟨r3, s3, tt⟩
            obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tt
            exact ⟨t1, (g2.trans a2).trans t2, t3, t4, t5, lift_soft st _ _ _ _ _ _ _ hsoft
              (lift_ref st _ _ _ _ _ _ _ _ _ (ev_run hsa) (lift_optref_miss st _ _ _ _ _ _ _ (ev_run a6) t6))⟩
          | some hit =>
            simp only [bind_ok]
            obtain ⟨gv, hsg, hmg⟩ := a6
            obtain ⟨b1, b2, b3⟩ := a3
            step with case_tail st toks src seeds hr he x f hf pos hit.«end» (by scalar_tac) hfit hB
              pat.value (some hit.value) pv (some gv)
              [.tok pos.val, .val (.node pv), .opt (some (.val (.node gv)))]
              (fun q a bs => (case_actions st (specSrc src) (specToks toks) pos.val q pos.val a pv bs).2 gv)
              s2 a1 (by rw [a2.1, g2.1]; exact hml) a5 a7 hmv' hmg
              as ⟨r3, s3, tt⟩
            obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tt
            exact ⟨t1, (g2.trans a2).trans t2, t3, t4, t5, lift_soft st _ _ _ _ _ _ _ hsoft
              (lift_ref st _ _ _ _ _ _ _ _ _ (ev_run hsa)
                (lift_optref_hit st _ _ _ _ _ _ _ _ _ (ev_run hsg) t6))⟩
  · rename_i hbt
    have hsoft : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "case") = false := by
      cases h : Spec.softAt (specSrc src) (specToks toks) pos.val (Spec.Body.word "case")
      · rfl
      · exact absurd (hb.mpr h) hbt
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [caseAlt, cx_seq, SQ_soft, hsoft])⟩

theorem case_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hP : RuleSpec st toks src .patterns pattern.parse_patterns x)
    (hG : RuleSpec st toks src .guard pattern.parse_guard x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    RawSpecS st toks src .case_block caseBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .case_block _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specS st toks src seeds pos x _ _ _ 0 _
      (case_alt st toks src seeds hr pos x _ (by scalar_tac) hfit he hp hP hG hB))
  rw [chain_run st _ _ .case_block pos.val [] caseAlt (case_not_leftRec st) (case_body st) n]
  rfl

theorem parse_case_block_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .patterns pattern.parse_patterns c)
    (hG : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .guard pattern.parse_guard c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c) :
    StmtSpec st toks src .case_block pattern.parse_case_block b := by
  rw [parse_case_block_eq]
  exact desc_stmt_step st toks src .case_block caseBody b
    (fun c hc => case_raw_step st toks src hr c (hP c hc) (hG c hc) (hB c hc))

end seedbed_python.parser
