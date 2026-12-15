import Proofs.Parser.ParamStarEtc
import Proofs.Parser.ParameterTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem def_nd_loop_eq (src : Slice U8) (s : Parser) (y : Usize) (q : Sequence) :
    parameter.repeat_param_no_default_loop src s y q =
      ndLoopBody parameter.parse_param_no_default parameter.repeat_param_no_default_loop src s y q := by
  rw [parameter.repeat_param_no_default_loop]
  rfl

theorem def_wd_loop_eq (src : Slice U8) (s : Parser) (y : Usize) (q : parameter.PairSequence) :
    parameter.repeat_param_with_default_loop src s y q =
      wdLoopBody defPairKit parameter.parse_param_with_default
        parameter.repeat_param_with_default_loop src s y q := by
  rw [parameter.repeat_param_with_default_loop]
  rfl

theorem def_slash_no_default_then_solid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (follow : parameter.Follow) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.slash_no_default_then src s pos b follow ⦃ r _ =>
      ∀ hit, r = .Ok (some hit) → SolidEnd toks hit.«end».val ⦄ := by
  unfold parameter.slash_no_default_then
  step with repeat_def_param_no_default_total toks b src s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ hg hr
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
        have hfe : parameter.follows s1 i follow ⦃ b => b = true ↔
            ∃ h : i.val < s1.tokens.val.length, (s1.tokens.val[i.val]).kind = defFollowKind follow ⦄ :=
          defSlashKit.follows_exact s1 i follow
        step with hfe as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
          have hwe : parameter.Follow.width follow ⦃ x => x.val = defFollowWidth follow ⦄ := defSlashKit.width_exact follow
          step with hwe as ⟨w, hw⟩
          have hw1 := defSlashKit.w_le follow
          have ht : s1.tokens = toks := g1.1
          have hlt2' : i.val < toks.val.length := by rw [← ht]; exact hlt2
          have hkk2' : (toks.val[i.val]'hlt2').kind = defSlashKit.kind follow := by
            subst ht; exact hkk2
          have hkS : (toks.val[val.«end».val]'(by rw [ht] at hlt; exact hlt)).kind = .Slash := by
            subst ht; exact hkk
          have hi' : i.val = val.«end».val + 1 := by scalar_tac
          have hR := hr
          unfold Room at hR
          have hw1' : w.val ≤ 1 := by rw [hw]; simpa [defSlashKit] using hw1
          step as ⟨i2, hi2⟩
          simp only [matched, bind_ok, WP.spec_ok]
          intro hit hh
          injection hh with h1
          injection h1 with h2
          subst h2
          have hso := solid_follow_k defSlashKit toks follow i.val hlt2' hkk2'
            ⟨by scalar_tac, by scalar_tac, by
              have e1 : i.val - 1 = val.«end».val := by scalar_tac
              simp only [e1]
              simp [hkS, Spec.isLayoutKind]⟩
          have hwv : w.val = defSlashKit.w follow := hw
          have e2 : i2.val = i.val + defSlashKit.w follow := by scalar_tac
          simp only [e2]
          exact hso
        · step*
      · step*

theorem parse_slash_no_default_def_solid (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    parameter.parse_slash_no_default src s pos b ⦃ r _ =>
      ∀ hit, r = .Ok (some hit) → SolidEnd toks hit.«end».val ⦄ := by
  unfold parameter.parse_slash_no_default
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
    step with WP.spec_and (def_slash_no_default_then_solid toks src s pos v .Comma hg hr hp)
      (slash_no_default_def_then_total toks src s pos v .Comma hg hr hp) as ⟨r1, s1, h1, h2⟩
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
        step with def_slash_no_default_then_solid toks src s1 pos v .Rpar h2 hr hp as ⟨r2, s2, h3⟩
        exact h3 _ ‹_›
      | some hit =>
        simp only []
        step*

end seedbed_python.parser
