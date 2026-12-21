import Proofs.TypeScript.Parser.TypeItems
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

theorem type_arguments_body_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (ih : TypeSpec src depth) :
    type_arguments_body src s pos depth ⦃ r out =>
      DelimitedPost (specSource src) false s r out
        (typeArgumentsReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold type_arguments_body typeArgumentsReply
  apply Post.bind (Parser.parser_take_spec s src pos .TypeDelimiter .Less h .type_arguments call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left t l _ ht vt _ _ ⟨hl, hlo, hhi⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (type_items_spec src t left.stop depth vt
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hlo) hhi ih)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro items u xs _ hu vu _ _ hx
  simp [← hu]
  apply Post.bind (Parser.parser_take_spec u src items.span.stop .TypeDelimiter .Greater vu
    .type_arguments call)
  · intro e w
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right w r _ _ vw hw _ ⟨hr, _, _⟩
  simp
  refine ⟨rfl, vw, by simp, by simp, _, {}, rfl, ⟨?_, hx.grow hw⟩, by simp⟩
  simp [hl, hr, specSpan]

end seedbed_typescript.parser.types
