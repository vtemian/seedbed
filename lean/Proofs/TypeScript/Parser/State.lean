import Proofs.TypeScript.Parser.Meaning
import Proofs.TypeScript.Parser.Terminal
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.Parser

@[step]
theorem parser_empty_spec (mode : token.Mode) :
    empty mode ⦃ s => s.mode = mode ∧ s.log.Valid ∧ s.log.live.val = 0 ∧
      s.log.tokens = [] ∧ s.arena.nodes.val = [] ⦄ := by
  unfold empty
  step as ⟨log, hv, hl, ht⟩
  step as ⟨arena, ha⟩
  simp [hv, hl, ht, ha]

@[step]
theorem parser_node_spec (s : Parser) (span : text.Span) (kind : tree.NodeKind)
    (h32 : U32.max < Usize.max) :
    node s span kind ⦃ r s' =>
      (r = .Err .TooLarge ∧ s' = s ∧ U32.max < s.arena.nodes.val.length) ∨
      ∃ id, r = .Ok ⟨id, span⟩ ∧ id.val = s.arena.nodes.val.length ∧ id.val ≤ U32.max ∧
        s'.mode = s.mode ∧ s'.log = s.log ∧ s'.arena.nodes.val = s.arena.nodes.val ++ [⟨span, kind⟩] ⦄ := by
  unfold node
  step with tree.Arena.arena_push_spec s.arena ⟨span, kind⟩ h32 as ⟨r, arena, hr⟩
  rcases hr with ⟨rfl, rfl, hl⟩ | ⟨id, rfl, hi, hb, ha⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hl]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    exact Or.inr ⟨id, rfl, hi, hb, rfl, rfl, ha⟩

end seedbed_typescript.parser.Parser
