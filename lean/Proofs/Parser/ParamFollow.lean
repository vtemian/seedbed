import Proofs.Parser.Ahead
import Proofs.Parser.Lookahead
import Proofs.Parser.OptList
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

structure FollowKit where
  F : Type
  follows : Parser → Usize → F → Result Bool
  width : F → Result Usize
  kind : F → token.TokenKind
  pegs : F → List (Spec.Peg Spec.Rule)
  tails : F → Nat → List (Spec.PTree Spec.Value)
  w : F → Nat
  w_le : ∀ f, w f ≤ 1
  w_layout : ∀ f, w f = 1 → Spec.isLayoutKind (kind f) = false
  follows_exact : ∀ (s : Parser) (pos : Usize) (f : F), follows s pos f ⦃ b => b = true ↔
    ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = kind f ⦄
  width_exact : ∀ f, width f ⦃ x => x.val = w f ⦄
  pegs_exec : ∀ (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : F),
    SQ st src toks n (pegs f) acc p =
      if Spec.kindAt toks p = some (kind f)
      then some (.ok (.seq (acc ++ tails f p)) (p + w f)) else some .fail

namespace FollowKit

def seqOf (K : FollowKit) (items : List (Spec.Peg Spec.Rule)) (f : K.F) : Spec.Peg Spec.Rule :=
  .seq (items ++ K.pegs f)

def followK (K : FollowKit) (toks : List Spec.Tok) (follow : K.F) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => if Spec.kindAt toks q = some (K.kind follow)
      then some (.ok (.seq (t :: K.tails follow q)) (q + K.w follow)) else some .fail
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

end FollowKit

theorem follow_eq_k (K : FollowKit) (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (p n : Nat) (N : Spec.Rule) (follow : K.F) :
    cx st src toks p n (.seq (.ref N :: K.pegs follow)) =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (K.followK toks follow) := by
  show SQ st src toks n _ [] p = _
  rw [SQ_ref]
  congr 1
  funext res
  cases res with
  | ok t q => simp [kont, K.pegs_exec, FollowKit.followK]
  | fail => simp [kont, FollowKit.followK]
  | cutFail => simp [kont, FollowKit.followK]
  | error => simp [kont, FollowKit.followK]

theorem sq_follow_k (K : FollowKit) (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (n : Nat) (follow : K.F) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st (specSrc src) (specToks toks) n (K.pegs follow) acc p =
      if Spec.kindAt (specToks toks) p = some (K.kind follow)
      then some (.ok (.seq (acc ++ K.tails follow p)) (p + K.w follow)) else some .fail :=
  K.pegs_exec st _ _ n acc p follow

theorem solid_follow_k (K : FollowKit) (toks : alloc.vec.Vec token.Token) (follow : K.F) (e : Nat)
    (hel : e < toks.val.length) (hkk : (toks.val[e]'hel).kind = K.kind follow)
    (hsol : 0 < e ∧ ∃ h : e - 1 < toks.val.length, Spec.isLayoutKind (toks.val[e - 1]).kind = false) :
    0 < e + K.w follow ∧ ∃ h : e + K.w follow - 1 < toks.val.length,
      Spec.isLayoutKind (toks.val[e + K.w follow - 1]).kind = false := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (K.w_le follow) with h0 | h1
  · simp only [h0, Nat.add_zero]
    exact hsol
  · simp only [h1, Nat.add_sub_cancel]
    refine ⟨by simp, by scalar_tac, ?_⟩
    simp [hkk, K.w_layout follow h1]

def thenK (K : FollowKit) (fN : RuleFn) (follow : K.F) : RuleFn := fun src s pos x => do
  let (r, s1) ← fN src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some param =>
      let b ← K.follows s1 param.«end» follow
      if b
      then
        let i ← K.width follow
        let i1 ← param.«end» + i
        let r1 ← matched param.value i1
        ok (r1, s1)
      else
        let r1 ← no_match tree.NodeId
        ok (r1, s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem then_follow_alt_k (K : FollowKit) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8)
    (seeds : Seeds) (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (follow : K.F) (pos y : Usize)
    (hact : ∀ q e v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq (.val (.node v) :: K.tails follow e))) = .node v)
    (f : Nat) (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (thenK K fN follow) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq (.ref N :: K.pegs follow))) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq (.ref N :: K.pegs follow))) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (K.followK (specToks toks) follow) := funext (fun n => follow_eq_k K st _ _ pos.val n N follow)
  rw [hF]
  unfold thenK
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAg := agrees_fuel_le st _ _ N _ _ hf _ g6
  have hAA := agree_of_agrees hAg (Q := fun _ _ => True) (fun _ _ _ => trivial)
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
      cases e with
      | InvalidSyntax _ => exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val N).bind _) = none
        rw [show Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val N = none from hAA]
        rfl
      | TooLarge => exact hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      step with K.follows_exact s1 hit.«end» follow as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 hit.«end».val (K.kind follow) g1.1 hlt hkk
        have hlt' : hit.«end».val < toks.val.length := by rw [← g1.1]; exact hlt
        step with K.width_exact follow as ⟨w, hw⟩
        have hw1 : w.val ≤ 1 := by rw [hw]; exact K.w_le follow
        step as ⟨i1, hi1⟩
        step as ⟨r1, hr1⟩
        subst hr1
        have hpe : pos.val ≤ hit.«end».val := g3.1
        have hi1' : i1.val = hit.«end».val + K.w follow := by rw [hi1, hw]
        refine ⟨g1, g2, ⟨by rw [hi1']; scalar_tac, by rw [hi1']; scalar_tac, g3.2.2⟩, ?_, ⟨g5, g7⟩,
          .seq (.val (.node v) :: K.tails follow hit.«end».val), ?_, ⟨v, hact _ _ v, hmv⟩⟩
        · unfold Solid
          simp only [hi1']
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (K.w_le follow) with h0 | h1
          · simp only [h0, Nat.add_zero]
            exact g4
          · simp only [h1, Nat.add_sub_cancel]
            refine ⟨by simp, by scalar_tac, ?_⟩
            have ht1 : s1.tokens = toks := g1.1
            have hkk' : (toks.val[hit.«end».val]'hlt').kind = K.kind follow := by
              simpa [ht1] using hkk
            simp [hkk', K.w_layout follow h1]
        · rw [hi1']
          exact eventually_bind hev (eventually_const (fun n => by simp [resOf, FollowKit.followK, hk']))
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 hit.«end».val (K.kind follow) g1.1 (fun h => hb (hbb.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
          simp [resOf, FollowKit.followK, hk']))⟩

end seedbed_python.parser
