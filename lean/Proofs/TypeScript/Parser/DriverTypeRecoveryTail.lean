import Proofs.TypeScript.Parser.DriverTypeRecovery
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_fallback

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {dot : Option token.Token} {x : token.Token}

abbrev cursorReply (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (dot : Option token.Token) (attempt : Initial.Reply Full.Node) :=
  cursorPost src q.pos.val s (recoverReply src q ctx dot attempt)

theorem Ready.arguments_spec [src.Fresh] (a : Ready src s t q ctx dot) :
    Delivers src (q.depth.val + 1) (cursorReply src s q ctx dot
      (Full.recoveryAnswer ctx q.pos.val (calls src q .type_arguments ctx (cursor q dot).val)))
      (.Call (.Delimited .TypeArguments) { q with pos := cursor q dot }
        (.Types (.AbsentArgs (head s q dot)))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children t { q with pos := cursor q dot } (.Delimited .TypeArguments) ctx rfl
      a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue src.spec) t r u
    (calls src q .type_arguments ctx (cursor q dot).val) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_arguments, head]
      exact cursor_pending_spec a.valid grow (by rw [reply.2]; cases dot <;> rfl)
    | Parse e =>
      cases e <;> simp only [after_arguments]
      case Miss =>
        have ready := a.grow more reply.1
        rw [reply.2]
        cases dot with
        | none => exact ready.decline
        | some => exact ready.done
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; cases dot <;> rfl
  | Ok value =>
    obtain ⟨_, _, tr, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type_arguments) rfl a.hi hit
    rw [hit, rel.cursor]
    exact a.success more span.stop tr (rel.cursor ▸ progress.1.le) rel.bound tokens

abbrev attachedReply (src : reader.Input) (q : full.Request) (ctx : Initial.Context) (x : token.Token) :=
  Full.recoveryAnswer ctx q.pos.val (Full.namedTypeArguments src.spec ctx false
    x.span.stop.val (calls src q .type_arguments ctx x.span.stop.val))

private theorem after_dot_spec [src.Fresh] (a : Ready src s t q ctx (some x)) :
    after_dot src t (head s q (some x)) ⦃ next u => Delivers src (q.depth.val + 1)
      (cursorReply src s q ctx (some x) (attachedReply src q ctx x)) next u ⦄ := by
  unfold after_dot attachedReply Full.namedTypeArguments
  apply WP.spec_bind (reader.scan_doc_spec src x.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← a.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨a.ext, rfl⟩
  | Ok next =>
    simp only [specScan, yield_expression.preceding_line_break_eq, Std.bind_ok, Full.namedTypeAttach]
    by_cases hl : (specToken next).precedingLineBreak = true
    · simp [hl]
      exact a.done
    · simp [hl, arguments, Std.bind_ok, WP.spec_ok]
      exact a.arguments_spec

theorem Ready.name_spec [src.Fresh] (a : Ready src s t q ctx (some x)) :
    Delivers src (q.depth.val + 1) (cursorReply src s q ctx (some x)
      (Initial.choiceReply
        (Full.recoveryAnswer ctx q.pos.val (calls src q .type_reference ctx x.span.stop.val))
        (attachedReply src q ctx x)))
      (.Call (.Node .TypeReference) { q with pos := x.span.stop }
        (.Types (.AbsentName (head s q (some x))))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children t { q with pos := x.span.stop } (.Node .TypeReference) ctx rfl
      a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue src.spec) t r u
    (calls src q .type_reference ctx x.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_name, head]
      exact cursor_pending_spec a.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_name]
      case Miss =>
        rw [reply.2]
        exact after_dot_spec (a.grow more reply.1)
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨_, _, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type_reference) rfl a.hi hit
    rw [hit, rel.1]
    exact a.success more p.span.stop tr (rel.1 ▸ progress.1.le) (rel.1 ▸ progress.2) tokens

end seedbed_typescript.parser.driver.type_fallback
