import Proofs.TypeScript.Parser.DriverControlStart
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.SwitchRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.switch

open Spec.TypeScript
open control

variable {src : Slice U8} {s t u : full.Parser} {lead : control.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

variable {id : Option full.NodeId} {test : Option Full.Node}

private theorem finish_spec (h : Ready src s t lead ctx first) (x : Opt src t id test)
    (ids : full.Items) (items : Initial.Items Full.Node)
    (rel : full.ItemsRel (specSource src) t ids items ids.span.stop.val)
    (le : lead.q.pos.val ≤ ids.span.stop.val) :
    finish src t lead id ids ⦃ next u => control.Goal src s lead first
      (Initial.bindReply (Full.controlCheck (specSource src) ctx ids.span.stop.val Full.clauseEnd)
        fun _ p => .hit (Full.clauseNode ctx lead.start.val test items) p {}) next u ⦄ := by
  unfold finish
  apply WP.spec_bind (check_spec src t ids.span.stop .End ctx h.mode)
  intro r eq
  rw [show Gate.allow .End = Full.clauseEnd from rfl] at eq
  cases r with
  | Err e =>
    cases e <;> simp only [Checked] at eq
    all_goals
      simp only [eq, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
  | Ok =>
    simp only [Checked] at eq
    simp only [eq, Initial.bindReply_pure, advance_eq, Std.bind_ok]
    let ready : Ready src s t (lead.moved ids.span.stop) ctx first :=
      ⟨h.mode, h.context, h.log, h.width, h.children, h.saved, h.ext, h.tokens,
        h.lo.trans le, rel.bounds.2⟩
    cases id with
    | none =>
      change some none = some test at x
      cases x
      simp only [Std.bind_ok]
      apply ready.emit_spec
      rw [full.decodeNode, ite_eq_left ⟨ready.lo, ready.hi⟩]
      simp only [ready.context, rel.2, Full.clauseNode, rel.span]
      rfl
    | some i =>
      unfold Opt full.resolveOptional at x
      obtain ⟨a, resolved, rfl⟩ := Option.map_eq_some_iff.mp x
      simp only [Std.bind_ok]
      apply ready.emit_spec
      rw [full.decodeNode, ite_eq_left ⟨ready.lo, ready.hi⟩]
      simp only [ready.context, resolved, rel.2, Full.clauseNode, rel.span]
      rfl

private theorem list_spec (h : Ready src s t lead ctx first) (x : Opt src t id test) :
    control.Goal src s lead first (Full.clauseList (specSource src) ctx (read src lead)
      lead.start.val test lead.q.pos.val)
      (.Call (.Items .StatementList) lead.q (.Statements (.Clause lead id))) t := by
  rw [Full.clauseList]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Items .StatementList) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.ItemsValue (specSource src)) t r u
    (read src lead .statement_list ctx lead.q.pos.val) at post
  obtain ⟨more, result⟩ := post
  simp only [driver.resume, resume_statement, after_list]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      rw [h.saved]
      exact pending_spec h.log (h.ext.trans more) (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2]
        exact (h.extend more result.1).decline_spec
      all_goals
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨h.ext.trans more, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok value =>
    obtain ⟨items, _, tr, hit, ⟨ids, rfl, rel⟩, seen⟩ := result
    obtain ⟨rfl, resolved⟩ := rel
    have ready : Ready src s u lead ctx (first.append tr) :=
      ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children,
        h.saved, h.ext.trans more, by simp [seen, h.tokens, Initial.Derivation.append], h.lo, h.hi⟩
    rw [hit, Full.import_bind_hit, Full.prependReply_append]
    exact finish_spec ready (arrow.optional_grow x more.2.2.1) ids items ⟨rfl, resolved⟩
      (Initial.run_hit_le hit)

theorem colon_spec (h : Ready src s t lead ctx first) (x : Opt src t id test) :
    colon src t lead id ⦃ next u => control.Goal src s lead first
      (Full.clauseColon (specSource src) ctx (read src lead)
        lead.start.val test lead.q.pos.val) next u ⦄ := by
  simp only [colon, advance_eq, Std.bind_ok, Full.clauseColon]
  apply h.required .Colon
    (fun u p => ok (.Call (.Items .StatementList) (lead.moved p).q
      (.Statements (.Clause (lead.moved p) id)), u))
    (Full.clauseList (specSource src) ctx (read src lead) lead.start.val test)
  intro u stop tr more ready
  rw [WP.spec_ok]
  exact list_spec ready (arrow.optional_grow x more.2.2.1)

theorem case_spec (h : Ready src s t lead ctx first) :
    control.Goal src s lead first (Full.clauseTest (specSource src) ctx
      (read src lead) lead.start.val lead.q.pos.val)
      (askStep lead .Expression .CaseTest) t := by
  rw [Full.clauseTest, Full.statementRead, Full.control_recover]
  apply h.ask_spec .Expression .CaseTest rfl
    (Full.missingExpressionReply (specSource src) ctx lead.q.pos.val)
    (fun v p => Full.clauseColon (specSource src) ctx (read src lead) lead.start.val (some v) p)
  · intro u _ ready
    rw [absent]
    exact ready.missing_spec
  intro u item v tr _ ready rel _ _
  rw [accept]
  exact colon_spec ready (id := some item.node.id) (test := some v)
    (some_opt rel.2.2)

end seedbed_typescript.parser.driver.switch
