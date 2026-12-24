import Proofs.TypeScript.Parser.ArrowBounds
import Proofs.TypeScript.Parser.ArrowEval
import Proofs.TypeScript.Parser.ArrowHead
import Proofs.TypeScript.Parser.ExpressionStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.expression

open Spec.TypeScript Spec.TypeScript.Initial

theorem arrow_step (src : Slice U8) (depth : Usize) (h32 : U32.max < Usize.max)
    (ih : SmallerExpressions src depth) : ArrowSpec src depth := by
  intro s pos h
  unfold parse_arrow_function
  split
  next hz =>
    subst depth
    simp [NodePost, Post, run, h]
  next =>
    step as ⟨d, hd⟩
    have he : depth.val = d.val + 1 := by scalar_tac
    rw [he, run_arrow, arrowReply]
    step with head.arrow_head_spec src s pos d h h32 as ⟨r, t, hp⟩
    obtain ⟨hm, vt, ha, hl, hr⟩ := hp
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      apply Post.mark
      refine ⟨hm, vt, ha, hl, ?_⟩
      cases e
      case Miss => exact ⟨hr.1, by rw [hr.2]; rfl⟩
      case TooLarge => exact hr
      all_goals rw [hr]; rfl
    | Ok p =>
      obtain ⟨x, tr, hx, ⟨hts, hps, hs⟩, ht⟩ := hr
      obtain ⟨hstart, hop, _, hq⟩ := arrow_head_bounds hx
      rw [hs] at hop
      rw [hts.1] at hstart
      simp [core.result.Result.Insts.CoreOpsTry.branch, hx, bindReply]
      rw [← hm]
      step with (ih d he).concise t p.arrow.stop vt as ⟨r, u, hp⟩
      obtain ⟨hm', vu, ha', hl', hr⟩ := hp
      cases r with
      | Err e =>
        cases e <;> simp [error.cut,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
          refine ⟨hm'.trans hm, vu, ha.trans ha', hl.trans hl', ?_⟩
        case Miss => rw [hr.2]; rfl
        case TooLarge => exact hr
        all_goals rw [hr]; rfl
      | Ok body =>
        obtain ⟨v, rest, hv, ⟨hspan, hb⟩, ht'⟩ := hr
        have bounds := (run_safe grammar (specSource src) d.val .concise_body (.root (specMode t.mode))
          p.arrow.stop.val hq v _ rest hv).bounds
        simp [error.cut, hv, cutReply, markReply]
        step with Parser.parser_node_spec u p.arrow .EqualsGreaterThanToken h32 as ⟨r, w, hw⟩
        rcases hw with ⟨rfl, rfl, hlarge⟩ | ⟨id, rfl, hi, _, hm'', ht'', hn⟩
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨hm'.trans hm, vu, ha.trans ha', hl.trans hl', Or.inl hlarge⟩
        have haw : u.arena.nodes.val <+: w.arena.nodes.val := by rw [hn]; simp
        have token : Means (specSource src) w.arena id (.mk x.2.2.span .equalsGreaterThanToken) := by
          rw [Means, hn, resolve_push _ _ hi]
          change p.arrow.start.val ≤ p.arrow.stop.val at hop
          simp [decodeNode, decodeKind, hs, hop, hq]
        have htypes := (hts.grow (t := w) (ha'.trans haw)).2
        have hparams := (hps.grow (t := w) (ha'.trans haw)).2
        have hbody := hb.grow (b := w.arena) haw
        unfold Means at token hbody
        have hlo : p.types.span.start.val ≤ body.span.stop.val := hstart.trans bounds.1
        simp
        apply Parser.parser_node_hit _ _ _ _ _ _ _ h32 (hm''.trans (hm'.trans hm))
          (ht'' ▸ vu) (ha.trans (ha'.trans haw)) (ht'' ▸ hl.trans hl')
        · simp [ht'', ht', ht, Derivation.append]
        · simp [decodeNode, decodeKind, hlo, bounds.2, htypes, hparams, token, hbody,
            hts.1, hspan, specSpan]

end seedbed_typescript.parser.expression
