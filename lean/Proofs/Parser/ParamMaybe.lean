import Proofs.Parser.ParamDefaultThen
import Proofs.Parser.PrimaryCall
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def maybeTailK (K : FollowKit) (follow : K.F) (param : tree.NodeId) (value : Option tree.NodeId) (e : Usize)
    (s2 : Parser) :
    Result (core.result.Result (Option (Hit NameDefaultPair)) error.ParseError × Parser) := do
  let b ← K.follows s2 e follow
  if b
  then
    let ndp ← action.name_default_pair param value
    let i ← K.width follow
    let i1 ← e + i
    let r2 ← matched ndp i1
    ok (r2, s2)
  else
    let r2 ← no_match NameDefaultPair
    ok (r2, s2)

def maybeThenK (K : FollowKit) (fParam : RuleFn) (follow : K.F) : PairFnT NameDefaultPair := fun source state pos budget => do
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
        let (value, «end») ←
          match val1 with
          | none => ok (none, param.«end»)
          | some hit => ok (some hit.value, hit.«end»)
        maybeTailK K follow param.value value «end» state2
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

theorem maybe_tail_spec_k (K : FollowKit) (s2 : Parser) (param : tree.NodeId) (value : Option tree.NodeId) (e : Usize)
    (follow : K.F) (hlen : e.val + 1 ≤ Usize.max) :
    maybeTailK K follow param value e s2 ⦃ r s' => s' = s2 ∧
      ((∃ h : e.val < s2.tokens.val.length, (s2.tokens.val[e.val]).kind = K.kind follow) →
        ∃ i1 : Usize, i1.val = e.val + K.w follow ∧ r = .Ok (some ⟨⟨param, value⟩, i1⟩)) ∧
      ((¬ ∃ h : e.val < s2.tokens.val.length, (s2.tokens.val[e.val]).kind = K.kind follow) →
        r = .Ok none) ⦄ := by
  unfold maybeTailK
  step with K.follows_exact s2 e follow as ⟨bb, hbb⟩
  split
  · rename_i hb
    have hpair : action.name_default_pair param value = ok ⟨param, value⟩ := rfl
    rw [hpair]
    simp only [bind_ok]
    step with K.width_exact follow as ⟨w, hw⟩
    have hw1 : w.val ≤ 1 := by rw [hw]; exact K.w_le follow
    step as ⟨i1, hi1⟩
    step as ⟨r3, hr3⟩
    subst hr3
    refine ⟨fun _ _ => ⟨i1, ?_, rfl⟩, fun h => absurd (hbb.mp hb) h⟩
    rw [hi1, hw]
  · rename_i hb
    step*



def maybeAltK (K : FollowKit) (rParam : Spec.Rule) (follow : K.F) : Spec.Peg Spec.Rule :=
  .seq (.ref rParam :: .opt (.ref .default) :: K.pegs follow)

theorem maybe_first_eq_k (K : FollowKit) (rParam : Spec.Rule) (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : K.F) (pos : Nat) :
    (fun n => cx st (specSrc src) (specToks toks) pos n (maybeAltK K rParam follow)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos rParam).bind
        (kont st (specSrc src) (specToks toks) n (.opt (.ref .default) :: K.pegs follow) []) := by
  funext n
  show SQ st _ _ n _ [] pos = _
  rw [SQ_ref]

theorem maybe_second_eq_k (K : FollowKit) (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (follow : K.F) (e : Nat) (v : Spec.Node) :
    (fun n => kont st (specSrc src) (specToks toks) n (.opt (.ref .default) :: K.pegs follow) []
      (resOf (.matched (.node v) e))) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] e .default).bind
        (optKR st (specSrc src) (specToks toks) n (K.pegs follow) ([] ++ [.val (.node v)]) e) := by
  funext n
  simp only [resOf, kont]
  rw [sq_opt_ref]

theorem opk_err {T : Type} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (N : Spec.Rule) (q f f' : Nat) (hf : f ≤ f') (nodes : View)
    (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) (hK : ∀ n, K n .error = some .error)
    {Q : Spec.PTree Spec.Value → Hit T → Prop} [Hitty T]
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    AgreeG (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind (K n))
      f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simpa [resOf] using hK n))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a



theorem pair_hit_k (K : FollowKit) (toks : alloc.vec.Vec token.Token) (s2 : Parser) (pos e i1 : Usize)
    (follow : K.F) (pair : NameDefaultPair) (hi1 : i1.val = e.val + K.w follow)
    (hpe : pos.val ≤ e.val) (hel : e.val < toks.val.length) (hsol : SolidEnd toks e.val)
    (hkk : (toks.val[e.val]'hel).kind = K.kind follow)
    (hb : PairBound s2.arena.nodes.val.length pair) :
    HitOkG toks pos s2 (.Ok (some ⟨pair, i1⟩)) ∧ SolidG toks (.Ok (some ⟨pair, i1⟩)) := by
  have hw := K.w_le follow
  refine ⟨⟨?_, ?_, hb⟩, ?_⟩
  · simp only [hi1]; scalar_tac
  · simp only [hi1]; scalar_tac
  · unfold SolidG
    simp only [hi1]
    exact solid_follow_k K toks follow _ hel hkk hsol

theorem maybe_then_alt_k (K : FollowKit) (fParam : RuleFn) (rParam : Spec.Rule) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R : Spec.Rule) (i : Nat) (follow : K.F) (pos y : Usize) (f : Nat)
    (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit1 : SeedsFit rParam seeds pos.val)
    (hfit2 : ∀ e : Nat, pos.val ≤ e → SeedsFit .default seeds e)
    (hact : ∀ q a d e, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq (.val (.node a) :: d :: K.tails follow e))) = .param a (Spec.optNode d))
    (hP : RuleSpec st toks src rParam fParam y)
    (hD : RuleSpec st toks src .default parameter.parse_default y) :
    AltSpecG st toks src seeds pos (maybeThenK K fParam follow) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (maybeAltK K rParam follow)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  rw [maybe_first_eq_k]
  unfold maybeThenK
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
      have ht2 : s2.tokens = toks := c1.1
      have hlen : s1.arena.nodes.val.length ≤ s2.arena.nodes.val.length := by
        have := c2.2.1.length_le
        simpa [viewOf, treeView] using this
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
          rw [maybe_second_eq_k K st src toks follow _ v1]
          exact opk_err st toks src _ _ _ _ hf _ _ (fun n => by simp [optKR]) _ c6
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        cases val2 with
        | none =>
          simp only []
          step with maybe_tail_spec_k K s2 param.value none param.«end» follow (by scalar_tac)
            as ⟨r3, s3, hs3, hyes, hno⟩
          subst hs3
          by_cases hk : ∃ h : param.«end».val < s3.tokens.val.length,
              (s3.tokens.val[param.«end».val]).kind = K.kind follow
          · obtain ⟨hlt2, hkk2⟩ := hk
            obtain ⟨i1, hi1, hr3⟩ := hyes hlt2 hkk2
            subst hr3
            have hk' := kindAt_of_at toks s3 param.«end».val (K.kind follow) ht2 hlt2 hkk2
            have hkk3 : (toks.val[param.«end».val]'hlt1).kind = K.kind follow := by
              simpa [ht2] using hkk2
            obtain ⟨hh1, hh2⟩ := pair_hit_k K toks s3 pos param.«end» i1 follow ⟨param.value, none⟩ hi1 h31 hlt1 g4
              hkk3 ⟨Nat.lt_of_lt_of_le h33 hlen, fun k hk => by simp at hk⟩
            refine ⟨c1, g2.trans c2, hh1, hh2, ⟨c5, c7⟩,
              .seq (.val (.node v1) :: .opt none :: K.tails follow param.«end».val), ?_,
              .param v1 none, ?_, v1, none, rfl, hmv1.grow c2.2, trivial⟩
            · simp only []
              rw [hi1]
              exact eventually_bind (ev_run hsa1) (by
                rw [maybe_second_eq_k K st src toks follow _ v1]
                exact eventually_bind (ev_run c6) (eventually_const (fun n => by
                  simp [optKR, resOf, K.pegs_exec, hk'])))
            · exact hact _ _ _ _
          · have hk' := kindAt_of_not_at toks s3 param.«end».val (K.kind follow) ht2 hk
            have hr3 := hno hk
            subst hr3
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              rw [maybe_second_eq_k K st src toks follow _ v1]
              exact eventually_bind (ev_run c6) (eventually_const (fun n => by
                simp [optKR, resOf, K.pegs_exec, hk'])))
        | some value =>
          simp only []
          obtain ⟨v2, hsa2, hmv2⟩ := c6
          obtain ⟨d1, d2, d3⟩ := c3
          have hlt3 : value.«end».val < toks.val.length := solidEnd_lt he c4
          step with maybe_tail_spec_k K s2 param.value (some value.value) value.«end» follow (by scalar_tac)
            as ⟨r3, s3, hs3, hyes, hno⟩
          subst hs3
          by_cases hk : ∃ h : value.«end».val < s3.tokens.val.length,
              (s3.tokens.val[value.«end».val]).kind = K.kind follow
          · obtain ⟨hlt2, hkk2⟩ := hk
            obtain ⟨i1, hi1, hr3⟩ := hyes hlt2 hkk2
            subst hr3
            have hk' := kindAt_of_at toks s3 value.«end».val (K.kind follow) ht2 hlt2 hkk2
            have hkk3 : (toks.val[value.«end».val]'hlt3).kind = K.kind follow := by
              simpa [ht2] using hkk2
            obtain ⟨hh1, hh2⟩ := pair_hit_k K toks s3 pos value.«end» i1 follow ⟨param.value, some value.value⟩ hi1
              (by scalar_tac) hlt3 c4 hkk3
              ⟨Nat.lt_of_lt_of_le h33 hlen, fun k hk => by
                have hk'' : value.value = k := by simpa using hk
                subst hk''
                exact d3⟩
            refine ⟨c1, g2.trans c2, hh1, hh2, ⟨c5, c7⟩,
              .seq (.val (.node v1) :: .opt (some (.val (.node v2))) :: K.tails follow value.«end».val), ?_,
              .param v1 (some v2), ?_, v1, some v2, rfl, hmv1.grow c2.2, hmv2⟩
            · simp only []
              rw [hi1]
              exact eventually_bind (ev_run hsa1) (by
                rw [maybe_second_eq_k K st src toks follow _ v1]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                  simp [optKR, resOf, K.pegs_exec, hk'])))
            · exact hact _ _ _ _
          · have hk' := kindAt_of_not_at toks s3 value.«end».val (K.kind follow) ht2 hk
            have hr3 := hno hk
            subst hr3
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              rw [maybe_second_eq_k K st src toks follow _ v1]
              exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by
                simp [optKR, resOf, K.pegs_exec, hk'])))


end seedbed_python.parser
