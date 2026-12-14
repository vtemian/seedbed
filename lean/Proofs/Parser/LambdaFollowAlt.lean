import Proofs.Parser.Ahead
import Proofs.Parser.Lookahead
import Proofs.Parser.LambdaBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def followKind : lambda.Follow → token.TokenKind
  | .Comma => .Comma
  | .Colon => .Colon

def followPeg : lambda.Follow → Spec.Peg Spec.Rule
  | .Comma => .tok .Comma
  | .Colon => .ahead (.tok .Colon)

def followTail : lambda.Follow → Nat → Spec.PTree Spec.Value
  | .Comma, e => .tok e
  | .Colon, _ => .empty

def followEnd : lambda.Follow → Nat → Nat
  | .Comma, e => e + 1
  | .Colon, e => e

def followK (toks : List Spec.Tok) (follow : lambda.Follow) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => if Spec.kindAt toks q = some (followKind follow)
      then some (.ok (.seq [t, followTail follow q]) (followEnd follow q)) else some .fail
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem follow_eq (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) (N : Spec.Rule)
    (follow : lambda.Follow) :
    cx st src toks p n (.seq [.ref N, followPeg follow]) =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (followK toks follow) := by
  simp only [cx, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  funext res
  cases res with
  | ok t q =>
    cases follow
    · by_cases hk : Spec.kindAt toks q = some .Comma <;>
        simp_all [followK, followPeg, followKind, followTail, followEnd, Spec.Peg.isCut, Spec.exec]
    · by_cases hk : Spec.kindAt toks q = some .Colon <;>
        simp_all [followK, followPeg, followKind, followTail, followEnd, Spec.Peg.isCut, Spec.exec, Spec.aheadRes]
  | fail => simp [followK]
  | cutFail => simp [followK]
  | error => simp [followK]

theorem follows_exact (s : Parser) (pos : Usize) (follow : lambda.Follow) :
    lambda.follows s pos follow ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = followKind follow ⦄ := by
  unfold lambda.follows
  cases follow
  · exact at_kind_spec s pos .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
  · exact at_kind_spec s pos .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])

theorem follow_width_exact (follow : lambda.Follow) :
    lambda.Follow.width follow ⦃ w => w.val = followEnd follow 0 ⦄ := by
  cases follow <;> simp [lambda.Follow.width, followEnd]

def thenFn (fN : RuleFn) (follow : lambda.Follow) : RuleFn := fun src s pos x => do
  let (r, s1) ← fN src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some param =>
      let b ← lambda.follows s1 param.«end» follow
      if b
      then
        let i ← lambda.Follow.width follow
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

theorem param_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.param_then src s pos b follow = thenFn lambda.parse_lambda_param follow src s pos b := by
  unfold lambda.param_then thenFn
  rfl

theorem then_follow_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (follow : lambda.Follow) (pos y : Usize)
    (hact : ∀ q e v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.val (.node v), followTail follow e])) = .node v)
    (f : Nat) (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (thenFn fN follow) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ref N, followPeg follow])) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ref N, followPeg follow])) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (followK (specToks toks) follow) := funext (fun n => follow_eq st _ _ pos.val n N follow)
  rw [hF]
  unfold thenFn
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
      step with follows_exact s1 hit.«end» follow as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 hit.«end».val (followKind follow) g1.1 hlt hkk
        have hlt' : hit.«end».val < toks.val.length := by rw [← g1.1]; exact hlt
        step with follow_width_exact follow as ⟨w, hw⟩
        have hw1 : w.val ≤ 1 := by rw [hw]; cases follow <;> simp [followEnd]
        step as ⟨i1, hi1⟩
        step as ⟨r1, hr1⟩
        subst hr1
        have hpe : pos.val ≤ hit.«end».val := g3.1
        have hi1' : i1.val = followEnd follow hit.«end».val := by
          rw [hi1, hw]; cases follow <;> simp [followEnd]
        refine ⟨g1, g2, ⟨by rw [hi1']; cases follow <;> simp [followEnd] <;> scalar_tac,
          by rw [hi1']; cases follow <;> simp [followEnd] <;> scalar_tac, g3.2.2⟩, ?_, ⟨g5, g7⟩,
          .seq [.val (.node v), followTail follow hit.«end».val], ?_, ⟨v, hact _ _ v, hmv⟩⟩
        · unfold Solid
          simp only [hi1']
          cases follow
          · refine ⟨by simp [followEnd], by simp [followEnd]; scalar_tac, ?_⟩
            simp only [followEnd, Nat.add_sub_cancel]
            have ht1 : s1.tokens = toks := g1.1
            have hkk' : (toks.val[hit.«end».val]'hlt').kind = .Comma := by simpa [ht1, followKind] using hkk
            simp [hkk', Spec.isLayoutKind]
          · exact g4
        · rw [hi1']
          exact eventually_bind hev (eventually_const (fun n => by simp [resOf, followK, hk']))
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 hit.«end».val (followKind follow) g1.1 (fun h => hb (hbb.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
          simp [resOf, followK, hk']))⟩

end seedbed_python.parser
