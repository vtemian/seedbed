import Proofs.TypeScript.Parser.FullNames
import Spec.TypeScript.Full.ReadNamedEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named

open Spec.TypeScript

private theorem parameter_decode {src : Source} {t : full.Parser} {p : full.Parsed}
    {v : Full.Node} {stop : Nat} (ctx : Initial.Context) (rel : full.NodeRel src t p v stop) :
    full.decodeNode src (full.decode src t.nodes.val)
      ⟨p.span, full.project ctx, .SingleParameter p.id⟩ =
      some (Full.Node.parameter ctx none v none none none v.span.stop) := by
  obtain ⟨_, hv, child⟩ := rel
  have hb := child.bounds
  rw [hv] at hb
  change p.span.start.val ≤ p.span.stop.val ∧ p.span.stop.val ≤ src.length at hb
  unfold full.Means at child
  rw [full.decodeNode, ite_eq_left hb]
  simp [child, Full.Node.parameter, hv, Full.Node.inContext, full.fullFlags_project, specSpan]

theorem read_single_parameter_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_single_parameter src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .single_parameter ctx q.pos.val) ⦄ := by
  unfold read_single_parameter
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.Read.run_single_parameter]
    step with primary.read_identifier_reference_spec src s { q with depth := d } ctx hm hc h h32
      as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨ext, ?_⟩
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      rw [hit, Full.singleParameterReply, rel.1, hc]
      refine full.push_node_spec ext h32 (parameter_decode ctx rel) ?_ tokens
      exact rel.2.1

theorem parse_single_parameter_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_single_parameter src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .single_parameter ctx q.pos.val) ⦄ := by
  rw [parse_single_parameter]
  simpa only [reader.Input.run_plain] using
    read_single_parameter_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.named
