import Proofs.TypeScript.Parser.BinaryForms
import Proofs.TypeScript.Parser.Bounds
import Proofs.TypeScript.Parser.Take
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.binary

open Spec.TypeScript Spec.TypeScript.Initial

theorem operator_spec (src : Slice U8) (s : Parser) (pos depth : Usize) (l : Level)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    operator src s pos l ⦃ r out => Post true (fun p => p.span.stop.val)
      (fun t p tok => pos.val < p.span.stop.val ∧ NodeRel (specSource src) t p (.mk tok.span l.shape))
      s r out (operatorReply l (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  unfold operator operatorReply tok
  apply WP.spec_bind (Pₘ := fun pair : token.TokenKind × tree.NodeKind =>
    specTokenKind pair.1 = l.kind ∧ ∀ t, decodeKind (specSource src) t pair.2 = some l.shape)
  · cases l <;> rw [WP.spec_ok] <;> exact ⟨rfl, fun _ => rfl⟩
  rintro ⟨symbol, kind⟩ ⟨hs, hk⟩
  change specTokenKind symbol = l.kind at hs
  rw [← hs]
  step with Parser.parser_take_spec s src pos .Normal symbol h l.rule
    (run grammar (specSource src) depth.val) as ⟨r, t, hp⟩
  obtain ⟨hm, hv, ha, hl, hr⟩ := hp
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨hm, hv, ha, hl, ?_⟩
    cases e <;> exact hr
  | Ok span =>
    obtain ⟨op, tr, he, ⟨hspan, hpos, hhi⟩, ht⟩ := hr
    have hlo := (tok_bounds he).1.le
    simp only [hspan, specSpan] at hlo
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_mono (Parser.parser_node_spec t span kind h32)
    rintro ⟨_, out⟩ (⟨rfl, rfl, hb⟩ | ⟨id, rfl, hi, _, hm', ht', hn⟩)
    · exact ⟨hm, hv, ha, hl, Or.inl hb⟩
    · refine ⟨hm'.trans hm, ht' ▸ hv, ?_, ht' ▸ hl, op, tr, he,
        ⟨hpos, hspan, ?_⟩, by rw [ht']; exact ht⟩
      · rw [hn]
        exact ha.trans (List.prefix_append ..)
      · rw [Means, hn, resolve_push _ _ hi]
        simp [decodeNode, hlo, hhi, hk, hspan]

end seedbed_typescript.parser.binary
