import Proofs.TypeScript.Parser.PostfixEval
import Proofs.TypeScript.Parser.PostfixFinish
import Proofs.TypeScript.Parser.PostfixSuffix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

private theorem left_loop_spec (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : ExpressionSpec src depth) (root : Parsed) (v : Node) (n : Nat)
    (s : Parser) (p : Parsed) (x : Node) (h : s.log.Valid)
    (hr : NodeRel (specSource src) s root v) (hx : NodeRel (specSource src) s p x)
    (hlo : root.span.stop.val ≤ p.span.stop.val) (hn : (specSource src).length - p.span.stop.val < n) :
    left_hand_side_body_loop depth src s p ⦃ result =>
      finishLeft root result ⦃ r out => NodeBodyPost (specSource src) s r out
        (suffixesReply v x (gather (suffixReply (specSource src) (.root (specMode s.mode)) depth.val)
          p.span.stop.val n)) ⦄ ⦄ := by
  induction n generalizing s p x with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n more =>
    unfold left_hand_side_body_loop
    step with suffix_spec src s p depth x h h32 hx ih as ⟨r, t, hp⟩
    obtain ⟨hm, vt, ha, hl, he⟩ := hp
    have hr' : NodeRel (specSource src) t root v := ⟨hr.1, hr.2.grow ha⟩
    cases r with
    | Err e =>
      cases e with
      | Miss =>
        simp only [WP.spec_ok, gather, he.2]
        exact finish_left_spec hm vt ha (he.1 rfl) hr' ⟨hx.1, hx.2.grow ha⟩
      | TooLarge =>
        simp [finishLeft]
        exact ⟨hm, vt, ha, hl, he⟩
      | Lexical _ | SyntaxError _ | Exhausted =>
        simp [finishLeft]
        exact ⟨hm, vt, ha, hl, by rw [gather, he]; rfl⟩
    | Ok next =>
      obtain ⟨f, tr, hf, ⟨hlt, hnext⟩, ht⟩ := he
      rw [hx.1] at hlt
      change p.span.stop.val < next.span.stop.val at hlt
      have hlt' := Nat.lt_of_le_of_lt hlo hlt
      have hb : v.span.stop < (f x).span.stop := by rw [hr.1, hnext.1]; exact hlt'
      have hupper := hnext.bounds.2
      have hn' : (specSource src).length - next.span.stop.val < n := by scalar_tac
      rw [suffixes_next v x n hf hlt hb]
      apply WP.spec_mono (more t next (f x) vt hr' hnext hlt'.le hn')
      intro result hs
      apply WP.spec_mono hs
      rintro ⟨r, out⟩ hpost
      rw [hm] at hpost
      apply Post.prepend _ hm ha hl ht
      exact hpost

private theorem left_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : ExpressionGroup src depth) :
    left_hand_side_body src s pos depth ⦃ r out => NodeBodyPost (specSource src) s r out
      (leftReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  unfold left_hand_side_body leftReply
  apply Post.bind
  · apply WP.spec_mono (ih.primary s pos h)
    rintro ⟨_, _⟩ hp
    apply Post.mark
    exact hp
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  intro base t v _ hm vt _ _ hv
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← hm]
  apply WP.spec_bind (left_loop_spec src depth h32 ih.expression base v
    ((specSource src).length - base.span.stop.val + 1) t base v vt hv hv (Nat.le_refl _)
    (Nat.lt_succ_self _))
  rintro ⟨u, p, e⟩ hp
  cases e <;> simpa [finishLeft, NodeBodyPost] using hp

theorem left_step (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : SmallerExpressions src depth) : LeftSpec src depth := by
  intro s pos h
  unfold parse_left_hand_side
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next =>
    step as ⟨saved, hs⟩
    subst saved
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_left]
    step with left_body_spec src s pos d h h32 (ih d he) as ⟨r, t, hp⟩
    exact Parser.parser_finish_spec hp h

end seedbed_typescript.parser.postfix
