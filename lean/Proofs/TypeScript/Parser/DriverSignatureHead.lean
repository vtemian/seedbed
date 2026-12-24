import Proofs.TypeScript.Parser.DriverSignaturePublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

def Head.aligned (head : Head) (span : text.Span) : Usize :=
  match head.lead.owner with
  | .Call => if head.types.isNone then span.start else head.start
  | .Construct | .Method .. => head.start

structure Head.Valid (src : Source) (t : full.Parser) (ctx : Initial.Context) (head : Head)
    (build : Full.SignatureBuilder) (types : Option Full.Delimited) (pos : Nat) : Prop where
  context : head.lead.q.context = full.project ctx
  own : Owner.Valid src t ctx head.lead.start head.lead.owner build
  typesRel : full.resolveOptionalItems src (full.decode src t.nodes.val) head.types =
      some (types.map Full.Delimited.items)
  lo : head.start.val ≤ pos
  span : ∀ (ps : Full.Delimited) (outer : text.Span), ps.span = specSpan outer →
    ∀ ty ending, (build types ps ty ending).span = ⟨(head.aligned outer).val, ending⟩

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context} {head : Head}
  {build : Full.SignatureBuilder} {ts : Option Full.Delimited} {pos : Nat} {lead : Lead}

theorem Head.Valid.grow (h : head.Valid src s ctx build ts pos) (hp : s.nodes.val <+: t.nodes.val) :
    head.Valid src t ctx build ts pos :=
  ⟨h.context, h.own.grow hp, full.resolveOptionalItems_grow h.typesRel hp, h.lo, h.span⟩

theorem Head.Valid.absent (hc : lead.q.context = full.project ctx)
    (own : Owner.Valid src s ctx lead.start lead.owner build)
    (lo : lead.start.val ≤ lead.q.pos.val) :
    Head.Valid src s ctx ⟨lead, none, lead.start⟩ build none lead.q.pos.val := by
  refine ⟨hc, own, rfl, lo, ?_⟩
  intro ps outer eq ty ending
  cases site : lead.owner <;> rw [site] at own <;> cases own
  case call =>
    change (⟨ps.span.start, ending⟩ : Span) = _
    rw [eq]
    simp [Head.aligned, site, specSpan]
  case construct hs =>
    simp [Full.Node.signature, Full.Node.inContext, Full.Node.span, Head.aligned, site, hs]
  case method hs _ _ =>
    simp [Full.NamedTail.build, Full.Node.inContext, Full.Node.span, Head.aligned, site]
    exact hs

def Lead.generic (lead : Lead) (span : text.Span) (items : full.Items) : Head :=
  ⟨lead, some items, match lead.owner with
    | .Call => span.start
    | .Construct | .Method .. => lead.start⟩

theorem Head.Valid.present {span : text.Span} {items : full.Items} {v : Full.Delimited}
    {stop : Nat} (hc : lead.q.context = full.project ctx)
    (own : Owner.Valid src s ctx lead.start lead.owner build)
    (lo : lead.start.val ≤ lead.q.pos.val) (advance : lead.q.pos.val ≤ stop)
    (rel : full.DelimitedRel src s span items v stop) :
    Head.Valid src s ctx (lead.generic span items) build (some v) span.stop.val := by
  have lower := lo.trans (advance.trans rel.cursor.le)
  refine ⟨hc, own, Option.map_eq_some_iff.mpr ⟨v.items, rel.inner.2, rfl⟩, ?_, ?_⟩
  · cases site : lead.owner <;> simp only [Lead.generic, site] <;> first | exact lower | exact rel.bounds.1
  intro ps outer _ ty ending
  cases site : lead.owner <;> rw [site] at own <;> cases own
  case call =>
    change (⟨v.span.start, ending⟩ : Span) = _
    rw [rel.outer]
    simp [Head.aligned, Lead.generic, site, specSpan]
  case construct hs =>
    simp [Full.Node.signature, Full.Node.inContext, Full.Node.span, Head.aligned, Lead.generic, site, hs]
  case method hs _ _ =>
    simp [Full.NamedTail.build, Full.Node.inContext, Full.Node.span, Head.aligned, Lead.generic, site]
    exact hs

theorem Head.Valid.parameters {span : text.Span} {items : full.Items} {ps : Full.Delimited}
    {stop : Nat} (h : head.Valid src s ctx build ts pos)
    (rel : full.DelimitedRel src s span items ps stop) (advance : pos ≤ stop) :
    Tail.Valid src s ctx ⟨head, items, head.aligned span, span.stop⟩ build ts ps := by
  refine ⟨h.context, h.own, h.typesRel, rel.inner, h.span ps span rel.outer, ?_⟩
  have lower := h.lo.trans (advance.trans rel.cursor.le)
  change (head.aligned span).val ≤ span.stop.val
  cases site : head.lead.owner <;> simp only [Head.aligned, site]
  · split <;> first | exact lower | exact rel.bounds.1
  all_goals exact lower

theorem after_parameters_ok (src : reader.Input) (s : full.Parser) (head : Head) (span : text.Span)
    (items : full.Items) :
    after_parameters src s head (.Ok (.Delimited span items)) =
      (do let next ← result src s ⟨head, items, head.aligned span, span.stop⟩; ok (next, s)) := by
  cases head with
  | mk lead types start =>
    cases lead with
    | mk q owner first saved =>
      cases owner <;> cases types <;>
        simp [after_parameters, Head.aligned, core.option.Option.is_none]

theorem after_types_ok (src : reader.Input) (s : full.Parser) (lead : Lead) (span : text.Span)
    (items : full.Items) :
    after_types src s lead (.Ok (.Delimited span items)) =
      (do let next ← parameters src s (lead.generic span items) span.stop; ok (next, s)) := by
  cases lead with
  | mk q owner start saved => cases owner <;> simp [after_types, Lead.generic]

end seedbed_typescript.parser.driver.signature
