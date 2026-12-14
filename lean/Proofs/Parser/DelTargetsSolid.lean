import Proofs.Parser.DelTargets
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def SolidEndL (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => SolidEnd toks hit.«end».val
  | .Ok none => True
  | .Err _ => True

theorem del_targets_solid_body (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize)
    (hfit : SeedsFit .del_target seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .del_target target.parse_del_target y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    delTargetsBody src s pos y ⦃ r _ => SolidEndL toks r ⦄ := by
  unfold delTargetsBody
  step with hS seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      simp only [SolidEndL]
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      simp only [SolidEndL]
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with dtg_gather_step st toks src seeds hr y (y.val / 2) first.«end»
        (fun e he' => tok_then_alt st toks src seeds .Comma .del_target
          target.parse_del_target e y (y.val / 2)
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he (Nat.le_refl _)
          (SeedsFit.later hfit (by scalar_tac)) hS) s1 first (.val (.node av)) items0 hq0i (Nat.le_refl _)
        g32 g4 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          simp only [SolidEndL]
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        have ht2 := b1.1
        step with optional_comma s2 val1.«end» as ⟨e2, he2⟩
        obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s2 he ht2 val1.«end» e2 c3 c1.1 he2
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        exact o1

def DelSolid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (st : Spec.Stubs) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .del_targets seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    target.parse_del_targets src s pos b ⦃ r _ => SolidEndL toks r ⦄

theorem del_targets_solid_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .del_target target.parse_del_target c) :
    DelSolid toks src st b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [parse_del_targets_eq]
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescendL_zero delTargetsBody src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    exact trivial
  · refine viaDescendL_pos delTargetsBody src s pos b (by scalar_tac) (fun y hy => ?_)
    exact del_targets_solid_body st toks src seeds hr pos y (SeedsFit.lower hfit (by decide)) he hp
      (hS y hy) s hg hml hm hms

end seedbed_python.parser
