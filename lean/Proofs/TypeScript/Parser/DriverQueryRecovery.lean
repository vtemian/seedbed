import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.FullEntity
import Spec.TypeScript.Full.QueryRecovery
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_query

open Spec.TypeScript

private theorem last_dot_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (hole : full.Parsed) (pos : Usize) (node : Full.Node) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) (rel : full.NodeRel src.spec s hole node hole.span.stop.val) :
    last_dot src s hole pos ⦃ r out => full.AtPost src.spec s r out
      (Full.queryDot src.spec ctx pos.val node) ⦄ := by
  unfold last_dot Full.queryDot
  step with reader.scan_doc_spec src pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Dot = .dot by rfl]
    by_cases hd : specTokenKind x.kind = .dot
    case neg =>
      simp only [ite_eq_right hd, WP.spec_ok]
      exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rel⟩, by simp⟩
    simp only [ite_eq_left hd]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hl⟩
    rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      have ext := full.Extends.append_log (s := s) hv ht
      exact ⟨ext, _, _, _, rfl, ⟨rfl, rel.grow ext⟩, by simp [ht]⟩

private theorem recover_loop_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hole : full.Parsed) (node : Full.Node) (fuel : Nat)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel src.spec s hole node hole.span.stop.val)
    (bound : src.spec.bytes.length - q.pos.val < fuel) :
    recover src s q hole ⦃ r out => full.AtPost src.spec s r out
      (Full.queryRecovery src.spec ctx q.pos.val q.depth.val node fuel) ⦄ := by
  induction fuel generalizing s q with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel ih =>
    rw [recover, recover_loop]
    rw [Full.queryRecovery_succ]
    simp only [trace.Trace.checkpoint, Std.bind_ok, Std.bind_assoc]
    apply WP.spec_bind (qualified.read_qualified_name_spec src s q ctx hm hc h h32)
    rintro ⟨r, t⟩ hp
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Err e =>
      erw [Std.bind_ok]
      cases e
      case TooLarge => erw [WP.spec_ok]; exact ⟨ext, post⟩
      case Exhausted =>
        erw [WP.spec_ok, post]
        exact ⟨ext, rfl⟩
      all_goals
        first | rw [post.2] | rw [post]
        apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
        rintro log ⟨valid, _, tokens⟩
        have grow : full.Extends s { t with log } := ⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩
        apply WP.spec_mono (last_dot_spec src { t with log } ctx hole q.pos node
          (hm.trans (congrArg specMode ext.1.symm)) valid (rel.grow grow))
        rintro ⟨_, _⟩ finish
        exact full.Post.retry grow tokens finish
    | Ok right =>
      change recover src t { q with pos := right.span.stop } hole ⦃ r out => _ ⦄
      obtain ⟨value, stop, first, hit, relation, tokens⟩ := post
      have cursor := relation.1
      subst stop
      have remaining := Full.Read.entityPart_remaining bound hit
      rw [hit]
      apply WP.spec_mono (ih t { q with pos := right.span.stop }
        (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 (rel.grow ext) remaining)
      rintro ⟨_, _⟩ rest
      exact full.Post.prepend (first := first) ext tokens Full.queryRecovery_committed rest

theorem missing_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (bound : q.pos.val ≤ src.spec.bytes.length) :
    missing src s q ⦃ r out => full.AtPost src.spec s r out
      (Full.queryRecovery src.spec ctx q.pos.val q.depth.val
        (Full.Node.missingType ctx q.pos.val) (src.spec.bytes.length - q.pos.val + 1)) ⦄ := by
  let n : full.Node := ⟨⟨q.pos, q.pos⟩, q.context, .MissingTypeReference⟩
  have hd : full.decodeNode src.spec (full.decode src.spec s.nodes.val) n =
      some (Full.Node.missingType ctx q.pos.val) := by
    rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) bound)]
    simp only [n, hc]
    rfl
  unfold missing
  apply WP.spec_bind (push_spec (s := s) h h32 hd rfl)
  rintro ⟨r, t⟩ ⟨ext, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨ext, Or.inl size⟩
  · have atHole : full.NodeRel src.spec t p (Full.Node.missingType ctx q.pos.val)
        p.span.stop.val := ⟨rfl, rel.2⟩
    change (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok p : core.result.Result full.Parsed error.ParseError)
      match cf with
      | .Continue val => recover src t q val
      | .Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (full.Parsed × Usize) (core.convert.FromSame error.ParseError) residual
        ok (r, t)) ⦃ r out => _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    apply WP.spec_mono (recover_loop_spec src t q ctx p _ _
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32 atHole (Nat.lt_succ_self _))
    rintro ⟨_, _⟩ result
    exact full.Post.retry ext (congrArg trace.Trace.entries same) result

end seedbed_typescript.parser.driver.type_query
