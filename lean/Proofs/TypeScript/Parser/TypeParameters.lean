import Proofs.TypeScript.Parser.Comma
import Proofs.TypeScript.Parser.Delimited
import Proofs.TypeScript.Parser.TypeParameter
import Proofs.TypeScript.Parser.TypeParametersEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

private theorem type_parameters_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    type_parameters_body src s pos depth ⦃ r out =>
      DelimitedPost (specSource src) false s r out
        (typeParametersReply (specSource src) ⟨specMode s.mode⟩ depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold type_parameters_body typeParametersReply
  apply Post.bind (Parser.parser_take_spec s src pos .TypeDelimiter .Less h .type_parameters call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left t l _ ht vt _ _ ⟨hl, _, he⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (parse_type_parameter_spec src t left.stop depth vt h32)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro p u n tr hu vu _ hr ⟨_, hn⟩
  have hb := (run_safe grammar (specSource src) depth.val .type_parameter ⟨specMode t.mode⟩
    left.stop.val he n _ tr hr).bounds
  simp [← hu]
  apply Post.bind (trailing_comma_spec src u p.span.stop vu hb.2 .type_parameters call)
  · intro e v
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro ⟨stop, comma⟩ v opt _ hv vv ha _ ⟨hc, hlo, hhi⟩
  simp [← hv]
  apply Post.bind (Parser.parser_take_spec v src stop .TypeDelimiter .Greater vv .type_parameters call)
  · intro e w
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right w r _ _ vw hw _ ⟨hrr, _, _⟩
  simp
  step with parser.Delimited.single_spec (t := w) (specSource src) left right stop comma
    (hn.grow (ha.trans hw)) (hb.1.trans hlo) hhi as ⟨list, hd, hend⟩
  refine ⟨rfl, vw, by simp, by simp, _, {}, ?_, hd, by simp⟩
  simp only [hl, hrr, specSpan, hend, ← hc]

theorem parse_type_parameters_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_type_parameters src s pos depth ⦃ r out =>
      DelimitedPost (specSource src) true s r out
        (run grammar (specSource src) depth.val .type_parameters ⟨specMode s.mode⟩ pos.val) ⦄ := by
  unfold parse_type_parameters
  split
  next hz =>
    subst depth
    simp [DelimitedPost, Post, run, h]
  next hz =>
    step as ⟨saved, hs⟩
    subst saved
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_type_parameters]
    step with type_parameters_body_spec src s pos d h h32 as ⟨r, t, hp⟩
    have hm := hp.mark .type_parameters "list" pos.val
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

end seedbed_typescript.parser.types
