import Proofs.TypeScript.Parser.TypeArguments
import Proofs.TypeScript.Parser.TypeReference
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

theorem arguments_step (src : Slice U8) (depth : Usize)
    (ih : ∀ d : Usize, depth.val = d.val + 1 → TypeSpec src d) : ArgumentsSpec src depth := by
  intro s pos h
  unfold parse_type_arguments
  split
  next hz =>
    subst depth
    simp [DelimitedPost, Post, run, h]
  next hz =>
    step as ⟨saved, hs⟩
    subst saved
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_type_arguments]
    step with type_arguments_body_spec src s pos d h (ih d he) as ⟨r, t, hp⟩
    have hm := hp.mark .type_arguments "list" pos.val
    cases r with
    | Ok p =>
      simp
      exact hm.close (by simp)
    | Err e =>
      cases e with
      | Miss =>
        simp
        step with hm.rollback h as ⟨log, hl⟩
        exact hl
      | Lexical _ | SyntaxError _ | Exhausted | TooLarge =>
        simp
        exact hm.close (by simp)

theorem type_group (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max) :
    TypeSpec src depth ∧ ArgumentsSpec src depth := by
  constructor
  · apply type_step src depth h32
    intro d hd
    exact (type_group src d h32).2
  · apply arguments_step
    intro d hd
    exact (type_group src d h32).1
termination_by depth.val
decreasing_by all_goals scalar_tac

theorem parse_type_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_type src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .type ⟨specMode s.mode⟩ pos.val) ⦄ :=
  (type_group src depth h32).1 s pos h

theorem parse_type_arguments_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_type_arguments src s pos depth ⦃ r out => DelimitedPost (specSource src) true s r out
      (run grammar (specSource src) depth.val .type_arguments ⟨specMode s.mode⟩ pos.val) ⦄ :=
  (type_group src depth h32).2 s pos h

end seedbed_typescript.parser.types
