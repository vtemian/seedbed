import Proofs.Parser.Cond
import Proofs.Parser.Assign
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem AltSpec.mono (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    {Q Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hq : ∀ nodes t hit, Q nodes t hit → Q' nodes t hit)
    (h : AltSpec st toks src seeds pos g x F f Q) : AltSpec st toks src seeds pos g x F f Q' := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  refine ⟨a1, a2, a3, a4, a5, ?_⟩
  match r, a6 with
  | .Ok none, h => exact h
  | .Ok (some hit), ⟨t, e, hq0⟩ => exact ⟨t, e, hq _ _ _ hq0⟩
  | .Err (.InvalidSyntax _), h => exact h
  | .Err (.TooDeep _), h => exact h
  | .Err .TooLarge, h => exact h

def noMatchFn : RuleFn := fun _ s _ _ => do
  let r ← no_match tree.NodeId
  ok (r, s)

theorem noMatch_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) :
    AltSpec st toks src seeds pos noMatchFn x (fun _ => some .fail) f Q := by
  intro s hg hml hm hms
  unfold noMatchFn
  step*
  subst_vars
  exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun _ => rfl)⟩

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

def nfK (k : token.TokenKind) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => if Spec.kindAt toks q = some k then some .fail else some (.ok (.seq [t, .empty]) q)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem nf_eq (p n : Nat) (N : Spec.Rule) (k : token.TokenKind) :
    cx st src toks p n (.seq [.ref N, .notAhead (.tok k)]) =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (nfK toks k) := by
  simp only [cx, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  funext res
  cases res with
  | ok t q =>
    by_cases hk : Spec.kindAt toks q = some k
    · simp [nfK, hk, Spec.Peg.isCut, Spec.notAheadRes]
    · simp [nfK, hk, Spec.Peg.isCut, Spec.notAheadRes]
  | fail => simp [nfK]
  | cutFail => simp [nfK]
  | error => simp [nfK]

end

def notFollowedFn (k : token.TokenKind) (fN : RuleFn) : RuleFn := fun src s pos x => do
  let (r, s1) ← fN src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some hit =>
      let b ← parser.«at» s1 hit.«end» k
      if b
      then
        let r1 ← no_match tree.NodeId
        ok (r1, s1)
      else ok (core.result.Result.Ok val, s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem not_followed_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (pos y : Usize)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.val (.node v), .empty])) = .node v)
    (f : Nat) (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (notFollowedFn k fN) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ref N, .notAhead (.tok k)])) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ref N, .notAhead (.tok k)])) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (nfK (specToks toks) k) := funext (fun n => nf_eq st _ _ pos.val n N k)
  rw [hF]
  unfold notFollowedFn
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
      step with at_kind_spec s1 hit.«end» k hk as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 hit.«end».val k g1.1 hlt hkk
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
          simp [resOf, nfK, hk']))⟩
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 hit.«end».val k g1.1 (fun h => hb (hbb.mpr h))
        simp only [WP.spec_ok]
        refine ⟨g1, g2, g3, g4, ⟨g5, g7⟩, .seq [.val (.node v), .empty], ?_, ⟨v, hact _ v, hmv⟩⟩
        exact eventually_bind hev (eventually_const (fun n => by simp [resOf, nfK, hk']))

end seedbed_python.parser
