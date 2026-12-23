import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.DriverImportToken
import Spec.TypeScript.Full.IfStatementRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.branch

open Spec.TypeScript

structure Ready (src : Slice U8) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens
  lo : lead.start.val ≤ lead.q.pos.val
  hi : lead.q.pos.val ≤ (specSource src).length

def Lead.moved (lead : Lead) (p : Usize) : Lead := {lead with q := {lead.q with pos := p}}

theorem advance_eq (lead : Lead) (p : Usize) : advance lead p = ok (lead.moved p) := rfl

abbrev read (src : Slice U8) (lead : Lead) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val

abbrev Goal (src : Slice U8) (s : full.Parser) (lead : Lead) (a : Initial.Reply Full.Node) :=
  Delivers src (lead.q.depth.val + 1) (nodePost src s a)

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {kw : Token} {pos : Nat} {test yes : Full.Node}
  {testId yesId : full.NodeId}

theorem Ready.move (h : Ready src s t lead ctx first) (p : Usize)
    (more : full.Extends t u) (lo : lead.q.pos.val ≤ p.val) (hi : p.val ≤ (specSource src).length)
    {tr : Initial.Derivation}
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    Ready src s u (lead.moved p) ctx (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, by simp [seen, h.tokens, Initial.Derivation.append], h.lo.trans lo, hi⟩

theorem Ready.failure_spec {rel : full.Parser → dispatch.Value → Full.Node → Nat → Prop}
    {err : dispatch.StageError} {z : Initial.Reply Full.Node} (h : Ready src s t lead ctx first)
    (phase : Phase) (post : dispatch.StagePost rel t (.Err err) u z)
    (answer : Initial.Reply Full.Node)
    (eq : ∀ why, z = .fail why →
      answer = Full.recoverExpression (specSource src) ctx lead.q.pos.val (.fail why)) :
    resume src u lead phase (.Err err) ⦃ next out => Goal src s lead answer next out ⦄ := by
  obtain ⟨ext, result⟩ := post
  have grow := h.ext.trans ext
  cases err with
  | Pending target =>
    simp only [resume, h.saved]
    exact pending_spec h.log grow (eq _ result.2)
  | Parse e =>
    cases e
    case Miss =>
      rw [eq _ result.2, Full.recoverExpression_miss]
      simp only [resume]
      apply WP.spec_bind (missing_expression_spec src s u ctx lead.q.pos
        (h.mode.trans (congrArg specMode ext.1.symm)) grow (depth := lead.q.depth.val + 1))
      intro k delivered
      rw [WP.spec_ok]
      exact delivered
    all_goals
      simp only [resume, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact result
    all_goals rw [eq _ result]; rfl

theorem Ready.emit_spec {no : Option Full.Node} {noId : Option full.NodeId}
    (h : Ready src s t lead ctx first)
    (testRel : full.Means (specSource src) t testId test)
    (yesRel : full.Means (specSource src) t yesId yes)
    (noRel : full.resolveOptional (full.decode (specSource src) t.nodes.val) noId = some no)
    (ending : (no.getD yes).span.stop = lead.q.pos.val) :
    emit t lead testId yesId noId ⦃ next out => Goal src s lead
      (.hit (Full.branchNode ctx lead.start.val test yes no) lead.q.pos.val first) next out ⦄ := by
  let node : full.Node :=
    ⟨⟨lead.start, lead.q.pos⟩, lead.q.context, .IfStatement testId yesId noId⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some (Full.branchNode ctx lead.start.val test yes no) := by
    unfold full.Means at testRel yesRel
    rw [full.decodeNode, ite_eq_left ⟨h.lo, h.hi⟩]
    simp [node, h.context, testRel, yesRel, noRel, Full.branchNode, ending] <;> rfl
  rw [emit]
  apply WP.spec_mono (publish_spec h.ext.2.1 h.width hd (full.decodeNode_span hd))
  rintro ⟨next, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  exact Delivers.done ⟨h.ext.trans more, _, _, first, rfl, ⟨item, rfl, rel⟩, by rw [log, h.tokens]⟩

end seedbed_typescript.parser.driver.branch
