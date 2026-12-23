import Proofs.TypeScript.Parser.DriverScopedBody
import Proofs.TypeScript.Parser.DriverParenReject
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.«scoped»

open Spec.TypeScript branch

variable {src : Slice U8} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {head : Full.Node} {headId : full.NodeId}

theorem label_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    label s q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .labelled_statement ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_labelled_statement _ rfl, Full.labelledReply]
  simp only [label, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.tagged
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .LabelIdentifier) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .label_identifier ctx q.pos.val) at answer
  obtain ⟨ext, post⟩ := answer
  simp only [driver.resume, resume_statement, after_label]
  cases r with
  | Err err =>
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨id, _, first, hit, ⟨item, rfl, rfl, span, valid⟩, seen⟩ := post
    have limits := valid.bounds
    rw [span] at limits
    rw [hit, Full.import_bind_hit, Full.afterLabel]
    have mode := hm.trans (congrArg specMode ext.1.symm)
    apply WP.spec_bind (import_token.take_spec src t item.span.stop .Colon .Token ctx
      mode ext.2.1 trivial)
    rintro ⟨result, u⟩ ⟨more, readColon⟩
    simp only [import_token.Mode.read, show specTokenKind .Colon = .colon by rfl] at readColon
    have grow := ext.trans more
    cases result with
    | Err e =>
      cases e
      case Miss =>
        rw [readColon.2]
        unfold paren_arrow.rollback
        apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
        rintro log ⟨validLog, _, tokens⟩
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, validLog, grow.2.2.1, by simp [tokens]⟩, tokens, rfl⟩
      all_goals
        simp only [failed, Std.bind_ok]
        erw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact readColon
      all_goals rw [readColon]; rfl
    | Ok colon =>
      obtain ⟨_, _, word, result, ⟨_, rfl, _, low, high⟩, tokens⟩ := readColon
      let lead : Lead := ⟨{q with pos := colon.stop}, item.span.start, s.log.live⟩
      have ready : Ready src s u lead ctx (first.append word) :=
        ⟨mode.trans (congrArg specMode more.1.symm), hc, h, h32, ih, rfl, grow,
          by simp [tokens, seen, Initial.Derivation.append], limits.1.trans low, high⟩
      rw [result, Full.import_bind_hit, Full.prependReply_append, span]
      apply WP.spec_bind (body_spec ready false (valid.grow more.2.2.1))
      intro next delivered
      rw [WP.spec_ok]
      exact delivered

end seedbed_typescript.parser.driver.«scoped»
