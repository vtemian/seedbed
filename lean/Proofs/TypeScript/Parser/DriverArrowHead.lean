import Proofs.TypeScript.Parser.DriverArrowLead
import Proofs.TypeScript.Parser.DriverPublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

structure HeadRel (src : Source) (s t : full.Parser) (ctx : Initial.Context)
    (head : Head) (a : Full.ArrowHead) (endPos : Nat) (report : Full.HintReport) : Prop where
  saved : head.saved = s.log.live
  context : head.context = full.project ctx
  start : head.start.val = a.start
  stop : head.body_start.val = endPos
  bounds : a.start ≤ endPos ∧ endPos ≤ src.length
  tokens : trace.view t.log.entries = trace.view s.log.entries ++ report
  decode : ∀ {u : full.Parser} {body : full.Parsed} {value : Full.Node},
    t.nodes.val <+: u.nodes.val → full.NodeRel src u body value body.span.stop.val →
    a.start ≤ body.span.stop.val →
    full.decodeNode src (full.decode src u.nodes.val)
      ⟨⟨head.start, body.span.stop⟩, head.context,
        .SimpleArrow head.pos head.modifier head.parameter_start head.parameter head.marker body.id⟩ =
      some (a.build ctx value)

def ModifierRel (src : Source) (s : full.Parser) (ctx : Initial.Context)
    (lead : arrow_read.Lead) (id : Option full.NodeId) : Prop :=
  ∀ {u : full.Parser}, s.nodes.val <+: u.nodes.val →
    full.resolveOptional (full.decode src u.nodes.val) id =
      some (lead.modifier.map (arrow_read.modifierNode ctx))

def markerNode (ctx : Initial.Context) (lead : arrow_read.Lead) : Full.Node :=
  Full.Node.inContext ctx (specSpan lead.marker.span) .equalsGreaterThanToken .nil

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context} {lead : arrow_read.Lead}
  {pos : Usize} {modifier : Option full.NodeId}

private theorem scanned_bounds {src : Full.Read.Input} (valid : lead.Scanned src ctx pos) :
    lead.start.val ≤ lead.marker.span.stop.val ∧ lead.marker.span.stop.val ≤ src.bytes.length := by
  have marker := (reader.scan_valid valid.2.2).1.1.bounds
  refine ⟨Nat.le_trans ?_ marker.1, marker.2⟩
  cases hm : lead.modifier with
  | none =>
    simp only [arrow_read.Lead.start, hm]
    exact (reader.scanned_bounds (x := lead.parameter) valid.2.1).1
  | some kw =>
    have next := (reader.scan_valid valid.2.1).1.1.bounds.1
    simp only [arrow_read.Lead.parameterStart, arrow_read.parameterPos, hm] at next
    simp only [arrow_read.Lead.start, hm]
    exact Nat.le_trans (reader.scanned_bounds (x := kw) (valid.1 kw hm)).1 next

theorem ModifierRel.grow (h : ModifierRel src s ctx lead modifier) (ext : full.Extends s t) :
    ModifierRel src t ctx lead modifier :=
  fun more => h (ext.2.2.1.trans more)

theorem head_rel {src : Full.Read.Input} {parameter : full.NodeId} {marker : full.Parsed}
    (valid : lead.Scanned src ctx pos) (mods : ModifierRel src t ctx lead modifier)
    (param : full.Means src t parameter (lead.parameterNode ctx))
    (arrow : full.NodeRel src t marker (markerNode ctx lead) lead.marker.span.stop.val)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++ Full.HintReport.bare lead.tokens) :
    HeadRel src s t ctx
      ⟨s.log.live, full.project ctx, lead.start, pos, modifier, lead.parameterStart pos,
        parameter, marker.id, marker.span.stop⟩
      (lead.head ctx pos) lead.marker.span.stop.val (Full.HintReport.bare lead.tokens) := by
  refine ⟨rfl, rfl, rfl, arrow.1.symm, scanned_bounds valid, tokens, ?_⟩
  intro u body value more rel lo
  obtain ⟨_, span, means⟩ := rel
  have hi := means.bounds.2
  rw [span] at hi
  have bounds : lead.start.val ≤ body.span.stop.val ∧ body.span.stop.val ≤ src.bytes.length := ⟨lo, hi⟩
  have hm := mods more
  have hp := param.grow more
  have ha := arrow.2.2.grow more
  unfold full.Means at hp ha means
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [full.resolveSimpleArrow, hm, hp, ha, means, Full.ArrowHead.build,
    arrow_read.Lead.head, span]
  rfl

end seedbed_typescript.parser.driver.arrow
