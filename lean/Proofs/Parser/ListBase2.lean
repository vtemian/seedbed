import Proofs.Parser.ListBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ActQL (st : Spec.Stubs) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat) (nodes : View)
    (t : Spec.PTree Spec.Value) (hit : Hit (alloc.vec.Vec tree.NodeId)) : Prop :=
  ∃ vs, (Spec.grammar st).action toks R p hit.«end».val t = .nodes vs ∧ MeansAll nodes hit.value.val vs

theorem agreesL_of_chain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (C : Nat → Option (Spec.Res Spec.Value))
    (hC : ∀ n, Spec.run (Spec.grammar st) src toks (n + 1) [] p R =
      (C n).map (Spec.ruleRes (Spec.grammar st) toks R p))
    (nodes : View) (f φ : Nat) (hφ : φ ≤ f + 1)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (h : AgreeV C f (ActQL st toks R p nodes) nodes.Big r) : AgreesL st src toks R p φ nodes r := by
  have ev : ∀ {x}, Eventually C x →
      SpecAns st src toks R p (Spec.Res.outcome (Spec.ruleRes (Spec.grammar st) toks R p x)) := by
    intro x hx
    obtain ⟨n₀, hn⟩ := hx
    refine ⟨n₀ + 1, fun n hn' => ?_⟩
    obtain ⟨m, rfl, hm⟩ := succ_of_le hn'
    unfold Spec.parseRule
    rw [hC m, hn m hm]
    rfl
  match r, h with
  | .Ok none, h => exact ev h
  | .Ok (some hit), ⟨t, h1, v, h2, h3⟩ =>
    refine ⟨v, ?_, h3⟩
    have := ev h1
    simp only [Spec.ruleRes, h2] at this
    exact this
  | .Err (.InvalidSyntax _), h => exact ev h
  | .Err (.TooDeep _), h =>
    have h0 : Spec.parseRule (Spec.grammar st) src toks (f + 1) R p = none := by
      unfold Spec.parseRule
      rw [hC f, show C f = none from h]
      rfl
    exact parseRule_none_le st src toks hφ h0
  | .Err .TooLarge, h => exact h

def RawSpecLW (k : Nat) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : ListFn) (x : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit R seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => ListPostW k st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄

abbrev RawSpecL := @RawSpecLW 0

theorem raw_of_altV {k : Nat} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (g : ListFn) (x pos : Usize) (s : Parser) (C : Nat → Option (Spec.Res Spec.Value))
    (hC : ∀ n, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (n + 1) [] pos.val R =
      (C n).map (Spec.ruleRes (Spec.grammar st) (specToks toks) R pos.val))
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (h : AltSpecVW k st toks src seeds pos g x C ((x.val + 1) / 2 - 1)
      (ActQL st (specToks toks) R pos.val)) :
    g src s pos x ⦃ r s' => ListPostW k st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄ := by
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, ifOk_fst a5, agreesL_of_chain st _ _ R _ C hC _ _ _ (by scalar_tac) r a6, ifOk_snd a5⟩

theorem raw_zeroV {k : Nat} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (g : ListFn) (x pos : Usize) (s : Parser) (hx : x.val = 0) (hg : Good toks s)
    (h : g src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄) :
    g src s pos x ⦃ r s' => ListPostW k st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄ := by
  refine WP.spec_mono h ?_
  rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
  refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
  simp only [AgreesL, hx]
  exact parseRule_zero st _ _ _ _

def viaDescendL (g : ListFn) : ListFn := fun src s pos b => do
  let r ← descend s pos b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => g src s pos val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r1, s)

theorem viaDescendL_zero (g : ListFn) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : x.val = 0) :
    viaDescendL g src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold viaDescendL
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · scalar_tac
  · cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        simp_all [resErr]

theorem viaDescendL_pos {P : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Parser → Prop}
    (g : ListFn) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : 0 < x.val)
    (hg : ∀ y, y.val + 1 = x.val → g src s pos y ⦃ r s' => P r s' ⦄) :
    viaDescendL g src s pos x ⦃ r s' => P r s' ⦄ := by
  unfold viaDescendL
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue y =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      exact hg _ hy
  · scalar_tac

theorem desc_list_step {k : Nat} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : ListFn) (b : Usize) (hg : ∀ c, c.val + 1 = b.val → RawSpecLW k st toks src R g c) :
    ListSpecW k st toks src R (viaDescendL g) b := by
  intro seeds s pos he hfit hgd hp hml hm hms
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescendL_zero g src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    refine ⟨hgd, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
    simp only [AgreesL, hb, Nat.zero_div]
    exact parseRule_zero st _ _ _ _
  · refine viaDescendL_pos g src s pos b (by scalar_tac) (fun y hy => ?_)
    have hf : (y.val + 1) / 2 = b.val / 2 := by rw [hy]
    have h := hg y hy seeds s pos he hfit hgd hp hml hm hms
    rw [hf] at h
    exact h

theorem agreesL_fuel_le (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (nodes : View) {φ f : Nat} (hf : f ≤ φ)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (h : AgreesL st src toks R p φ nodes r) : AgreesL st src toks R p f nodes r := by
  match r, h with
  | .Ok none, h => exact h
  | .Ok (some hit), h => exact h
  | .Err (.InvalidSyntax _), h => exact h
  | .Err (.TooDeep _), h => exact parseRule_none_le st src toks hf h
  | .Err .TooLarge, h => exact h

end seedbed_python.parser
