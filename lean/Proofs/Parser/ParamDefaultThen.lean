import Proofs.Parser.KvPair2
import Proofs.Parser.LambdaHitty
import Proofs.Parser.ParamFollow
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defaultThenK (K : FollowKit) (fParam : RuleFn) (follow : K.F) : PairFnT NameDefaultPair := fun source state pos budget => do
  let (r, state1) ← fParam source state pos budget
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
          let b ← K.follows state2 value.«end» follow
          if b
          then
            let pair ← action.name_default_pair param.value (some value.value)
            let i ← K.width follow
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

def defaultAltK (K : FollowKit) (rParam : Spec.Rule) (follow : K.F) : Spec.Peg Spec.Rule :=
  .seq (.ref rParam :: .ref .default :: K.pegs follow)

theorem default_first_eq_k (K : FollowKit) (rParam : Spec.Rule) (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : K.F) (pos : Nat) :
    (fun n => cx st (specSrc src) (specToks toks) pos n (defaultAltK K rParam follow)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos rParam).bind
        (kont st (specSrc src) (specToks toks) n (.ref .default :: K.pegs follow) []) := by
  funext n
  show SQ st _ _ n _ [] pos = _
  rw [SQ_ref]

theorem default_second_eq_k (K : FollowKit) (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : K.F) (e : Nat) (v : Spec.Node) :
    (fun n => kont st (specSrc src) (specToks toks) n (.ref .default :: K.pegs follow) []
      (resOf (.matched (.node v) e))) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] e .default).bind
        (kont st (specSrc src) (specToks toks) n (K.pegs follow) ([] ++ [.val (.node v)])) := by
  funext n
  simp only [resOf, kont]
  rw [SQ_ref]

theorem default_then_alt_k (K : FollowKit) (fParam : RuleFn) (rParam : Spec.Rule) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R : Spec.Rule) (i : Nat) (follow : K.F) (pos y : Usize) (f : Nat)
    (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit1 : SeedsFit rParam seeds pos.val)
    (hfit2 : ∀ e : Nat, pos.val ≤ e → SeedsFit .default seeds e)
    (hact : ∀ q a d e, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq (.val (.node a) :: .val (.node d) :: K.tails follow e))) = .param a (some d))
    (hP : RuleSpec st toks src rParam fParam y)
    (hD : RuleSpec st toks src .default parameter.parse_default y) :
    AltSpecG st toks src seeds pos (defaultThenK K fParam follow) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (defaultAltK K rParam follow)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  rw [default_first_eq_k]
  unfold defaultThenK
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
          rw [default_second_eq_k K st src toks follow _ v1]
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
            rw [default_second_eq_k K st src toks follow _ v1]
            exact lc_none st toks src _ _ _ _ c6)
        | some value =>
          simp only []
          obtain ⟨v2, hsa2, hmv2⟩ := c6
          obtain ⟨d1, d2, d3⟩ := c3
          have hlen : s1.arena.nodes.val.length ≤ s2.arena.nodes.val.length := by
            have := c2.2.1.length_le
            simpa [viewOf, treeView] using this
          have ht2 : s2.tokens = toks := c1.1
          step with K.follows_exact s2 value.«end» follow as ⟨bb, hbb⟩
          split
          · rename_i hb
            obtain ⟨hlt2, hkk2⟩ := hbb.mp hb
            have hk' := kindAt_of_at toks s2 value.«end».val (K.kind follow) ht2 hlt2 hkk2
            have hlt2' : value.«end».val < toks.val.length := by rw [← ht2]; exact hlt2
            have hpair : action.name_default_pair param.value (some value.value) =
                ok ⟨param.value, some value.value⟩ := rfl
            rw [hpair]
            simp only [bind_ok]
            step with K.width_exact follow as ⟨w, hw⟩
            have hw1 : w.val ≤ 1 := by rw [hw]; exact K.w_le follow
            step as ⟨i1, hi1⟩
            step as ⟨r3, hr3⟩
            subst hr3
            have hi1' : i1.val = value.«end».val + K.w follow := by rw [hi1, hw]
            have hev : Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
                rParam).bind (kont st (specSrc src) (specToks toks) n (.ref .default :: K.pegs follow) []))
                (.ok (.seq (.val (.node v1) :: .val (.node v2) :: K.tails follow value.«end».val))
                  (value.«end».val + K.w follow)) :=
              eventually_bind (ev_run hsa1) (by
                rw [default_second_eq_k K st src toks follow _ v1]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                  simp [kont, resOf, K.pegs_exec, hk'])))
            refine ⟨c1, g2.trans c2, ⟨by rw [hi1']; scalar_tac,
              by rw [hi1']; scalar_tac, ?_, ?_⟩, ?_, ⟨c5, c7⟩,
              (.seq (.val (.node v1) :: .val (.node v2) :: K.tails follow value.«end».val)), (by simp only []; rw [hi1']; exact hev),
              .param v1 (some v2), hact _ _ _ _, v1, some v2, rfl, hmv1.grow c2.2, hmv2⟩
            · exact Nat.lt_of_lt_of_le h33 hlen
            · intro k hk
              have hk'' : value.value = k := by simpa using hk
              subst hk''
              exact d3
            · unfold SolidG
              simp only [hi1']
              have hkk' : (toks.val[value.«end».val]'hlt2').kind = K.kind follow := by
                simpa [ht2] using hkk2
              exact solid_follow_k K toks follow _ hlt2' hkk' c4
          · rename_i hb
            have hk' := kindAt_of_not_at toks s2 value.«end».val (K.kind follow) ht2
              (fun h => hb (hbb.mpr h))
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit NameDefaultPair))›
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              rw [default_second_eq_k K st src toks follow _ v1]
              exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                simp [kont, resOf, K.pegs_exec, hk'])))

end seedbed_python.parser
