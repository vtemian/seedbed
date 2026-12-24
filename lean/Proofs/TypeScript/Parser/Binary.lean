import Proofs.TypeScript.Parser.BinaryEval
import Proofs.TypeScript.Parser.BinaryLoop
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.binary

open Spec.TypeScript Spec.TypeScript.Initial

private theorem chain_step (l : Level) (src : Slice U8) (depth : Usize)
    (h32 : U32.max < Usize.max) (ih : SmallerExpressions src depth) :
    NodeSpec (fun bytes s pos d => chain bytes s pos d l) l.target src depth := by
  intro s pos h
  dsimp only
  unfold chain
  split
  next hz =>
    subst depth
    cases l <;> simp [NodePost, Post, Level.target, run, h]
  next hz =>
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    have smaller := ih d he
    rw [he, run_chain, chainReply]
    apply Post.bindCommitted (last := fun p => p.span.stop.val) (rel := NodeRel (specSource src))
    · apply WP.spec_mono (operand_spec src s pos d l h smaller)
      rintro ⟨_, _⟩ hp
      apply Post.mark
      exact hp
    · intro v q
      exact rest_ne_miss _ _ _ _ _ _ _
    · intro e t
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    intro left t x _ hm ht _ _ hx
    simp [core.result.Result.Insts.CoreOpsTry.branch, ← hm]
    exact chain_loop_spec l src d h32 smaller _ t left x ht hx (Nat.lt_succ_self _)

theorem shift_step (src : Slice U8) (depth : Usize)
    (h32 : U32.max < Usize.max) (ih : SmallerExpressions src depth) : ShiftSpec src depth := by
  intro s pos h
  unfold parse_shift
  exact chain_step .Shift src depth h32 ih s pos h

theorem multiplicative_step (src : Slice U8) (depth : Usize)
    (h32 : U32.max < Usize.max) (ih : SmallerExpressions src depth) : MultiplicativeSpec src depth := by
  intro s pos h
  unfold parse_multiplicative
  exact chain_step .Multiplicative src depth h32 ih s pos h

end seedbed_typescript.parser.binary
