import Proofs.TypeScript.Parser.DriverControlLead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.control

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

def Phase.expr : Phase → Bool
  | .CaseTest | .SwitchTest => true
  | _ => false

def Phase.contextFor (phase : Phase) (ctx : Initial.Context) : Initial.Context :=
  if phase.expr then ctx.enter .allowIn else ctx

def child (lead : Lead) (phase : Phase) : full.Request :=
  {lead.q with context := if phase.expr then {lead.q.context with allow_in := true} else lead.q.context}

def askStep (lead : Lead) (k : rule.NodeRule) (phase : Phase) : Step :=
  .Call (.Node k) (child lead phase) (.Statements (.Control lead phase))

theorem ask_eq (lead : Lead) (k : rule.NodeRule) (phase : Phase) :
    ask lead k phase = ok (askStep lead k phase) := by
  cases phase <;> simp [ask, askStep, child, Phase.expr, Std.bind_ok]

private def Rel (src : Source) (pos : Nat) (k : rule.NodeRule) (u : full.Parser)
    (x : dispatch.Value) (v : Full.Node) (stop : Nat) : Prop :=
  dispatch.CursorValue src pos u x v stop ∧ (plainNode k = true → v.span.stop = stop)

private theorem child_spec (h : Ready src s t lead ctx first) (phase : Phase) (k : rule.NodeRule)
    (good : nodeLike k = true) :
    enter src t (child lead phase) (.Node k) ⦃ next u => Delivers src lead.q.depth.val
      (relatedPost (Rel (specSource src) lead.q.pos.val k) t
        (nodeRun (specSource src) lead.q.depth.val k (phase.contextFor ctx) lead.q.pos.val)) next u ⦄ := by
  have hm : (phase.contextFor ctx).mode = specMode t.mode := by
    unfold Phase.contextFor
    split <;> exact h.mode
  have hc : (child lead phase).context = full.project (phase.contextFor ctx) := by
    unfold child Phase.contextFor
    split <;> simp only [h.context]; rfl
  have ih : Children src (child lead phase).depth.val := h.children
  by_cases plain : plainNode k = true
  · apply WP.spec_mono (ih.node (q := child lead phase) k plain hm hc h.ext.2.1)
    rintro ⟨step, u⟩ go
    apply go.mono
    rintro r out ⟨ext, post⟩
    refine ⟨ext, ?_⟩
    cases r with
    | Err e => cases e <;> exact post
    | Ok value =>
      obtain ⟨v, _, tr, hit, ⟨item, rfl, rfl, span, means⟩, seen⟩ := post
      exact ⟨v, _, tr, hit, ⟨Or.inl ⟨item, rfl, rfl, span, means⟩,
        fun _ => congrArg Span.stop span⟩, seen⟩
  apply WP.spec_mono (ih.cursorNode (q := child lead phase) k good hm hc h.ext.2.1)
  rintro ⟨step, u⟩ go
  apply go.mono
  rintro r out ⟨ext, post⟩
  refine ⟨ext, ?_⟩
  cases r with
  | Err e => cases e <;> exact post
  | Ok value =>
    obtain ⟨v, p, tr, hit, relation, seen⟩ := post
    exact ⟨v, p, tr, hit, ⟨relation, fun e => False.elim (plain e)⟩, seen⟩

theorem Ready.ask_spec (h : Ready src s t lead ctx first) (k : rule.NodeRule)
    (phase : Phase) (good : nodeLike k = true) (miss : Initial.Reply Full.Node)
    (next : Full.Node → Nat → Initial.Reply Full.Node)
    (failed : ∀ u, full.Extends t u → Ready src s u lead ctx first →
      absent src u lead phase ⦃ r out => Goal src s lead first miss r out ⦄)
    (passed : ∀ (u : full.Parser) (item : cursor.Read) (v : Full.Node) (tr : Initial.Derivation),
      full.Extends t u → Ready src s u (lead.moved item.stop) ctx (first.append tr) →
      full.NodeRel (specSource src) u item.node v item.node.span.stop.val →
      lead.q.pos.val ≤ item.stop.val → (plainNode k = true → v.span.stop = item.stop.val) →
      accept src u (lead.moved item.stop) phase item.node ⦃ r out =>
        Goal src s lead (first.append tr) (next v item.stop.val) r out ⦄) :
    Goal src s lead first (Full.controlStep
      (nodeRun (specSource src) lead.q.depth.val k (phase.contextFor ctx) lead.q.pos.val)
      miss next) (askStep lead k phase) t := by
  apply Delivers.call (Nat.lt_succ_self _) (child_spec h phase k good)
  intro r u post
  obtain ⟨more, result⟩ := post
  simp only [driver.resume, resume_statement, resume]
  cases r with
  | Err e =>
    cases e with
    | Pending target =>
      simp only [h.saved]
      exact pending_spec h.log (h.ext.trans more) (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2]
        exact failed u more (h.extend more result.1)
      all_goals
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨h.ext.trans more, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, p, tr, hit, ⟨rel, exactEnd⟩, seen⟩ := result
    obtain ⟨item, eq, valid⟩ := cursor.unpack_spec rel (nodeRun_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    simp only [eq, advance_eq, Std.bind_ok, hit, Full.controlStep, valid.end_eq, Full.prependReply_append]
    exact passed u item v tr more ready valid.node_rel (valid.lo.trans valid.gap)
      (fun e => (exactEnd e).trans valid.end_eq)

end seedbed_typescript.parser.driver.control
