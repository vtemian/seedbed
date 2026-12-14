import Proofs.Parser.LambdaParamsAlt1
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem slash_no_default_then_solid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (follow : lambda.Follow) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    lambda.slash_no_default_then src s pos b follow ⦃ r _ =>
      ∀ hit, r = .Ok (some hit) → SolidEnd toks hit.«end».val ⦄ := by
  unfold lambda.slash_no_default_then
  step with repeat_param_no_default_total toks b src s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ hg hr
    (by unfold SeqOk; simp [alloc.vec.Vec.new]; scalar_tac) as ⟨r1, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3⟩ := g3 val rfl
    by_cases h : val.«end» = pos
    · simp only [h, ↓reduceIte]
      step*
    · simp only [h, ↓reduceIte]
      step with at_kind_spec s1 val.«end» .Slash
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        step as ⟨i, hi⟩
        step with follows_exact s1 i follow as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
          step with follow_width_exact follow as ⟨w, hw⟩
          have hw1 : w.val ≤ 1 := by rw [hw]; cases follow <;> simp [followEnd]
          have hR := hr
          unfold Room at hR
          have hlt2' : i.val < toks.val.length := by rw [← g1.1]; exact hlt2
          step as ⟨i2, hi2⟩
          simp only [matched, bind_ok, WP.spec_ok]
          intro hit hh
          injection hh with h1
          injection h1 with h2
          subst h2
          have ht : s1.tokens = toks := g1.1
          refine ⟨by cases follow <;> simp [followEnd] at hw <;> scalar_tac, ?_⟩
          cases follow
          · refine ⟨by simp [followEnd] at hw; scalar_tac, ?_⟩
            have e1 : i2.val - 1 = i.val := by simp [followEnd] at hw; scalar_tac
            simp only [e1]
            have hk : (toks.val[i.val]'(by rw [ht] at hlt2; exact hlt2)).kind = .Comma := by
              subst ht; exact hkk2
            simp [hk, Spec.isLayoutKind]
          · refine ⟨by simp [followEnd] at hw; scalar_tac, ?_⟩
            have e1 : i2.val - 1 = val.«end».val := by simp [followEnd] at hw; scalar_tac
            simp only [e1]
            have hk : (toks.val[val.«end».val]'(by rw [ht] at hlt; exact hlt)).kind = .Slash := by
              subst ht; exact hkk
            simp [hk, Spec.isLayoutKind]
        · step*
      · step*

theorem parse_lambda_slash_no_default_solid (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    lambda.parse_lambda_slash_no_default src s pos b ⦃ r _ =>
      ∀ hit, r = .Ok (some hit) → SolidEnd toks hit.«end».val ⦄ := by
  unfold lambda.parse_lambda_slash_no_default
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf0, hcf0⟩
  cases cf0 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf0
      subst hcf0
      step*
  | Continue v =>
    simp only [unbranch] at hcf0
    step with WP.spec_and (slash_no_default_then_solid toks src s pos v .Comma hg hr hp)
      (slash_no_default_then_total toks src s pos v .Comma hg hr hp) as ⟨r1, s1, h1, h2⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step with slash_no_default_then_solid toks src s1 pos v .Colon h2 hr hp as ⟨r2, s2, h3⟩
        exact h3 _ ‹_›
      | some hit =>
        simp only []
        step*

end seedbed_python.parser
