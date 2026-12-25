import Proofs.TypeScript.Parser.DriverChainRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.chain

open Spec.TypeScript

private theorem State.first_spec (p : State) (pos : Nat) (x : token.Token)
    (t : full.Parser) (question : full.NodeId) (ext : full.Extends p.s t)
    (seen : full.Means p.source t question
      (Full.Node.inContext p.ctx (specToken x).span .questionDotToken .nil))
    (bound : x.span.stop.val ≤ p.source.length)
    (tokens : trace.view t.log.entries = trace.view p.s.log.entries ++ Full.HintReport.bare [specToken x]) :
    p.sends (Full.chainBody p.source p.ctx p.read pos (specToken x))
      (.Call (.Access .OptionalSuffix) (p.q x.span.stop)
        (.ChainStart (p.q x.span.stop) p.s.log.live question)) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (p.children t (p.q x.span.stop) (.Access .OptionalSuffix) p.ctx rfl
      (p.mode.trans (congrArg specMode ext.1.symm)) rfl ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.AccessValue p.source) t r u
    (p.read .optional_suffix p.ctx x.span.stop.val) at post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  simp only [resume, after_first, Full.chainBody]
  rw [show (specToken x).span.stop = x.span.stop.val by rfl]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      apply optional.pending_post p.valid grow
      rw [result.2]
      rfl
    | Parse e =>
      cases e <;> simp only [failed, Std.bind_ok, WP.spec_ok] <;> apply Delivers.done <;>
        refine ⟨grow, ?_⟩
      case TooLarge => exact result
      case Miss => rw [result.2]; rfl
      all_goals rw [result]; rfl
  | Ok x' =>
    obtain ⟨a, _, tr, hit, ⟨first, rfl, rfl, action⟩, got⟩ := result
    have progress := Full.Read.incremental_progress (r := .optional_suffix) rfl bound hit
    let c : full.Chain := ⟨question, first, alloc.vec.Vec.new _, first.stop⟩
    let v := Full.chainLead p.ctx (specToken x) a first.stop.val
    let firstTrace := Full.chainTrace pos (specToken x) first.stop.val tr
    have ready : p.Ready u c v firstTrace := ⟨grow,
      ⟨seen.grow more.2.2.1, ⟨action, rfl, progress.2⟩, .nil, rfl⟩,
      progress.2, by simp [got, tokens, firstTrace, Full.chainTrace]⟩
    rw [hit]
    apply WP.spec_bind (p.rest_spec _ ready (Nat.lt_succ_self _))
    intro k ok
    rw [WP.spec_ok]
    exact ok

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k out => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.ChainValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .optional_chain ctx q.pos.val)) k out ⦄ := by
  rw [Full.run_incremental_optional_chain _ rfl, Full.chainEntry]
  unfold start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := reader.scanned_bounds (x := x) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .QuestionDot = .questionDot by rfl]
    by_cases start : specTokenKind x.kind = .questionDot
    case neg =>
      simp only [ite_eq_right start, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left start, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    have decode : full.decodeNode src.spec (full.decode src.spec s.nodes.val)
        ⟨x.span, q.context, .QuestionDotToken⟩ =
        some (Full.Node.inContext ctx (specSpan x.span) .questionDotToken .nil) := by
      rw [full.decodeNode, ite_eq_left bounds, hc]
      rfl
    step with primary.record_spec (x := x) (marks := []) h h32 decode rfl as ⟨r, t, answer⟩
    obtain ⟨ext, post⟩ := answer
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
      cases e
      case TooLarge => exact post
      case Miss => cases post.2
      all_goals cases post
    | Ok question =>
      obtain ⟨_, _, _, hit, rel, tokens⟩ := post
      cases hit
      let p : State := ⟨src, s, ctx, q.depth, hm, h, h32, ih⟩
      have stop : x.span.stop = question.span.stop := UScalar.eq_of_val_eq rel.1
      have child : {q with pos := question.span.stop} = p.q x.span.stop := by
        simp only [p, State.q, hc, stop]
      rw [WP.spec_ok, child]
      exact p.first_spec q.pos.val x t question.id ext rel.2.2 bounds.2 tokens

end seedbed_typescript.parser.driver.chain
