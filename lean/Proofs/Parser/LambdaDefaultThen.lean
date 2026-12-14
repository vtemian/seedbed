import Proofs.Parser.KvPair2
import Proofs.Parser.LambdaHitty
import Proofs.Parser.LambdaSlashStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defaultThen (follow : lambda.Follow) : PairFnT NameDefaultPair := fun source state pos budget => do
  let (r, state1) ← lambda.parse_lambda_param source state pos budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match NameDefaultPair
      ok (r1, state1)
    | some param =>
      let (r1, state2) ← parameter.parse_default source state1 param.«end» budget
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none =>
          let r2 ← no_match NameDefaultPair
          ok (r2, state2)
        | some value =>
          let b ← lambda.follows state2 value.«end» follow
          if b
          then
            let pair ← action.name_default_pair param.value (some value.value)
            let i ← lambda.Follow.width follow
            let i1 ← value.«end» + i
            let r2 ← matched pair i1
            ok (r2, state2)
          else
            let r2 ← no_match NameDefaultPair
            ok (r2, state2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit NameDefaultPair)) (core.convert.FromSame error.ParseError) residual
        ok (r2, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit NameDefaultPair)) (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem param_default_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.param_default_then src s pos b follow = defaultThen follow src s pos b := by
  unfold lambda.param_default_then defaultThen
  rfl

def defaultAlt (follow : lambda.Follow) : Spec.Peg Spec.Rule :=
  .seq [.ref .lambda_param, .ref .default, followPeg follow]

theorem default_first_eq (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : lambda.Follow) (pos : Nat) :
    (fun n => cx st (specSrc src) (specToks toks) pos n (defaultAlt follow)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos .lambda_param).bind
        (kont st (specSrc src) (specToks toks) n [.ref .default, followPeg follow] []) := by
  funext n
  show SQ st _ _ n _ [] pos = _
  rw [SQ_ref]

theorem default_second_eq (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : lambda.Follow) (e : Nat) (v : Spec.Node) :
    (fun n => kont st (specSrc src) (specToks toks) n [.ref .default, followPeg follow] []
      (resOf (.matched (.node v) e))) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] e .default).bind
        (kont st (specSrc src) (specToks toks) n [followPeg follow] ([] ++ [.val (.node v)])) := by
  funext n
  simp only [resOf, kont]
  rw [SQ_ref]

theorem default_then_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R : Spec.Rule) (i : Nat) (follow : lambda.Follow) (pos y : Usize) (f : Nat)
    (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit1 : SeedsFit .lambda_param seeds pos.val)
    (hfit2 : ∀ e : Nat, pos.val ≤ e → SeedsFit .default seeds e)
    (hact : ∀ q a d e, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.val (.node a), .val (.node d), followTail follow e])) = .param a (some d))
    (hP : RuleSpec st toks src .lambda_param lambda.parse_lambda_param y)
    (hD : RuleSpec st toks src .default parameter.parse_default y) :
    AltSpecG st toks src seeds pos (defaultThen follow) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (defaultAlt follow)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  rw [default_first_eq]
  unfold defaultThen
  step with hP seeds s pos he hfit1 hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err err =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, trivial, trivial, trivial, ke_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit NameDefaultPair))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some param =>
      simp only []
      obtain ⟨v1, hsa1, hmv1⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      have hlt1 : param.«end».val < toks.val.length := solidEnd_lt he g4
      step with hD seeds s1 param.«end» he (hfit2 _ h31) g1 hlt1 (by rw [g2.1]; exact hml) g5 g7
        as ⟨r2, s2, h2⟩
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y' => exact nomatch y'
        | Err err =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨c1, g2.trans c2, trivial, trivial, trivial, ?_⟩
          refine agreeG_bind (run_mono_fn st _ _ _ _) (ev_run hsa1) ?_
          rw [default_second_eq st src toks follow _ v1]
          exact ke_err st toks src _ _ _ _ hf _ _ _ _ c6
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        cases val2 with
        | none =>
          simp only []
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit NameDefaultPair))›
          refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
          exact eventually_bind (ev_run hsa1) (by
            rw [default_second_eq st src toks follow _ v1]
            exact lc_none st toks src _ _ _ _ c6)
        | some value =>
          simp only []
          obtain ⟨v2, hsa2, hmv2⟩ := c6
          obtain ⟨d1, d2, d3⟩ := c3
          have hlen : s1.arena.nodes.val.length ≤ s2.arena.nodes.val.length := by
            have := c2.2.1.length_le
            simpa [viewOf, treeView] using this
          have ht2 : s2.tokens = toks := c1.1
          step with follows_exact s2 value.«end» follow as ⟨bb, hbb⟩
          split
          · rename_i hb
            obtain ⟨hlt2, hkk2⟩ := hbb.mp hb
            have hk' := kindAt_of_at toks s2 value.«end».val (followKind follow) ht2 hlt2 hkk2
            have hlt2' : value.«end».val < toks.val.length := by rw [← ht2]; exact hlt2
            have hpair : action.name_default_pair param.value (some value.value) =
                ok ⟨param.value, some value.value⟩ := rfl
            rw [hpair]
            simp only [bind_ok]
            step with follow_width_exact follow as ⟨w, hw⟩
            have hw1 : w.val ≤ 1 := by rw [hw]; cases follow <;> simp [followEnd]
            step as ⟨i1, hi1⟩
            step as ⟨r3, hr3⟩
            subst hr3
            have hi1' : i1.val = followEnd follow value.«end».val := by
              rw [hi1, hw]; cases follow <;> simp [followEnd]
            have hev : Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
                .lambda_param).bind (kont st (specSrc src) (specToks toks) n [.ref .default, followPeg follow] []))
                (.ok (.seq [.val (.node v1), .val (.node v2), followTail follow value.«end».val])
                  (followEnd follow value.«end».val)) :=
              eventually_bind (ev_run hsa1) (by
                rw [default_second_eq st src toks follow _ v1]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                  simp [kont, resOf, SQ_follow, hk'])))
            refine ⟨c1, g2.trans c2, ⟨by rw [hi1']; cases follow <;> simp [followEnd] <;> scalar_tac,
              by rw [hi1']; cases follow <;> simp [followEnd] <;> scalar_tac, ?_, ?_⟩, ?_, ⟨c5, c7⟩,
              .seq [.val (.node v1), .val (.node v2), followTail follow value.«end».val], (by simp only []; rw [hi1']; exact hev),
              .param v1 (some v2), hact _ _ _ _, v1, some v2, rfl, hmv1.grow c2.2, hmv2⟩
            · exact Nat.lt_of_lt_of_le h33 hlen
            · intro k hk
              have hk'' : value.value = k := by simpa using hk
              subst hk''
              exact d3
            · unfold SolidG
              simp only [hi1']
              cases follow
              · refine ⟨by simp [followEnd], by simp [followEnd]; scalar_tac, ?_⟩
                simp only [followEnd, Nat.add_sub_cancel]
                have hkk' : (toks.val[value.«end».val]'hlt2').kind = .Comma := by
                  simpa [ht2, followKind] using hkk2
                simp [hkk', Spec.isLayoutKind]
              · exact c4
          · rename_i hb
            have hk' := kindAt_of_not_at toks s2 value.«end».val (followKind follow) ht2
              (fun h => hb (hbb.mpr h))
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit NameDefaultPair))›
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              rw [default_second_eq st src toks follow _ v1]
              exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                simp [kont, resOf, SQ_follow, hk'])))

end seedbed_python.parser
