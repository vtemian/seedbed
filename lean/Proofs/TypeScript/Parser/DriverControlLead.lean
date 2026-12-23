import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.ControlRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.control

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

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

abbrev Goal (src : Slice U8) (s : full.Parser) (lead : Lead) (first : Initial.Derivation)
    (a : Initial.Reply Full.Node) :=
  Delivers src (lead.q.depth.val + 1) (nodePost src s (Initial.prependReply first a))

abbrev Opt (src : Slice U8) (t : full.Parser) (id : Option full.NodeId) (x : Option Full.Node) :=
  full.resolveOptional (full.decode (specSource src) t.nodes.val) id = some x

theorem some_opt {i : full.NodeId} {v : Full.Node}
    (h : full.Means (specSource src) t i v) : Opt src t (some i) (some v) := by
  unfold full.Means at h
  simp [Opt, full.resolveOptional, h]

theorem Ready.move (h : Ready src s t lead ctx first) (p : Usize)
    (more : full.Extends t u) (lo : lead.q.pos.val ≤ p.val) (hi : p.val ≤ (specSource src).length)
    {tr : Initial.Derivation}
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    Ready src s u (lead.moved p) ctx (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, by simp [seen, h.tokens, Initial.Derivation.append], h.lo.trans lo, hi⟩

theorem Ready.extend (h : Ready src s t lead ctx first) (more : full.Extends t u)
    (tokens : u.log.tokens = t.log.tokens) : Ready src s u lead ctx first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, by rw [tokens, h.tokens], h.lo, h.hi⟩

theorem Ready.emit_spec (h : Ready src s t lead ctx first) (kind : full.Kind) (v : Full.Node)
    (decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      ⟨⟨lead.start, lead.q.pos⟩, lead.q.context, kind⟩ = some v) :
    emit t lead kind ⦃ next out => Goal src s lead first (.hit v lead.q.pos.val {}) next out ⦄ := by
  rw [emit]
  apply WP.spec_mono (publish_spec h.ext.2.1 h.width decode (full.decodeNode_span decode))
  rintro ⟨next, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  exact Delivers.done ⟨h.ext.trans more, _, _, first.append {}, rfl, ⟨item, rfl, result⟩,
    by simp [log, h.tokens, Initial.Derivation.append]⟩

theorem Ready.decline_spec (h : Ready src s t lead ctx first) :
    decline t lead.saved ⦃ next out => Goal src s lead first (.fail .miss) next out ⦄ := by
  simp only [decline, h.saved]
  apply WP.spec_bind (trace.Trace.rollback h.log h.ext.2.1 h.ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  exact Delivers.done ⟨⟨h.ext.1, valid, h.ext.2.2.1, by simp [tokens]⟩, tokens, rfl⟩

theorem Ready.missing_spec (h : Ready src s t lead ctx first) :
    (do let k ← missing_expression src t lead.q.pos; ok (k, t)) ⦃ next out =>
      Goal src s lead first (Full.missingExpressionReply (specSource src) ctx lead.q.pos.val)
        next out ⦄ := by
  apply WP.spec_bind (missing_expression_spec src s t ctx lead.q.pos h.mode h.ext
    (depth := lead.q.depth.val + 1))
  intro k delivered
  rw [WP.spec_ok]
  unfold Goal
  have eq : Initial.prependReply first
      (Full.missingExpressionReply (specSource src) ctx lead.q.pos.val) =
      Full.missingExpressionReply (specSource src) ctx lead.q.pos.val := by
    unfold Full.missingExpressionReply
    split <;> rfl
  rw [eq]
  exact delivered

end seedbed_typescript.parser.driver.control
