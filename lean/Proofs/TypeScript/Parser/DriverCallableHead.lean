import Proofs.TypeScript.Parser.DriverCallableResult
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

structure Head.Valid (src : Source) (s : full.Parser) (ctx : Initial.Context)
    (head : Head) (origin : Full.CallableOrigin) (types : Option Full.Delimited)
    (cursor : Nat) : Prop where
  context : head.lead.q.context = full.project ctx
  site : Origin.Rel src s ctx head.origin origin
  typeParameters : full.resolveOptionalItems src (full.decode src s.nodes.val) head.types =
    some (types.map Full.Delimited.items)
  anchor : head.anchor.val = origin.anchor cursor
  start : ∀ ps, origin.afterPrefix types = true → head.start.val = firstByte origin types ps
  lower : head.lead.q.pos.val ≤ cursor
  lo : origin.afterPrefix types = true → head.start.val ≤ cursor

def Head.aligned (head : Head) (span : text.Span) : Head :=
  { head with start := match head.origin with
    | .Function => if head.types.isSome then head.start else span.start
    | .Constructor _ => head.start }

variable {src : Source} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {origin : Full.CallableOrigin} {types : Option Full.Delimited} {cursor : Nat}

theorem Head.Valid.grow (h : head.Valid src s ctx origin types cursor)
    (hp : s.nodes.val <+: t.nodes.val) : head.Valid src t ctx origin types cursor :=
  ⟨h.context, h.site.grow hp, full.resolveOptionalItems_grow h.typeParameters hp,
    h.anchor, h.start, h.lower, h.lo⟩

theorem Head.Valid.generic {lead : Lead} {span : text.Span} {items : full.Items}
    {values : Full.Delimited} {stop : Nat} (hc : lead.q.context = full.project ctx)
    (rel : full.DelimitedRel src s span items values stop) (lower : lead.q.pos.val ≤ span.stop.val) :
    Head.Valid src s ctx ⟨lead, .Function, span.start, span.stop, some items⟩
      .function (some values) span.stop.val := by
  refine ⟨hc, True.intro, ?_, rfl, ?_, lower, fun _ => rel.bounds.1⟩
  · exact Option.map_eq_some_iff.mpr ⟨values.items, rel.inner.2, rfl⟩
  · intro ps _
    exact congrArg Span.start rel.outer.symm

theorem Head.Valid.construct {lead : Lead} {id : Option full.NodeId} {start anchor : Usize}
    {items : Option full.Items} {modifier : Option Token} {kw : Token}
    (hc : lead.q.context = full.project ctx)
    (site : Origin.Rel src s ctx (.Constructor id) (.construct modifier kw))
    (resolved : full.resolveOptionalItems src (full.decode src s.nodes.val) items =
      some (types.map Full.Delimited.items))
    (ha : anchor.val = kw.span.stop) (hs : start.val = (modifier.getD kw).span.start)
    (lo : start.val ≤ cursor) (lower : lead.q.pos.val ≤ cursor) :
    Head.Valid src s ctx ⟨lead, .Constructor id, start, anchor, items⟩
      (.construct modifier kw) types cursor :=
  ⟨hc, site, resolved, ha, fun _ _ => hs, lower, fun _ => lo⟩

private theorem typePresence {items : Option full.Items} {table : full.Table}
    (h : full.resolveOptionalItems src table items = some (types.map Full.Delimited.items)) :
    items.isSome = types.isSome := by
  cases items with
  | none =>
    cases types with
    | none => rfl
    | some => simp [full.resolveOptionalItems] at h
  | some xs =>
    rw [full.resolveOptionalItems] at h
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
    cases types with
    | none => cases eq
    | some => rfl

private theorem Head.Valid.aligned_eq (h : head.Valid src s ctx origin types cursor)
    (span : text.Span) : (head.aligned span).start =
      if origin.afterPrefix types then head.start else span.start := by
  have site := h.site
  cases hk : head.origin <;> rw [hk] at site <;> cases origin
  case Function.function =>
    simp only [Head.aligned, hk, typePresence h.typeParameters, Full.CallableOrigin.afterPrefix]
    rfl
  case Constructor.construct =>
    simp only [Head.aligned, hk, Full.CallableOrigin.afterPrefix, ↓reduceIte]
  all_goals exact False.elim site

private theorem bare_start (ps : Full.Delimited) (h : origin.afterPrefix types = false) :
    firstByte origin types ps = ps.span.start := by
  cases origin <;> cases types <;> first | rfl | simp [Full.CallableOrigin.afterPrefix] at h

theorem Head.Valid.parameters {span : text.Span} {items : full.Items}
    {ps : Full.Delimited} {stop : Nat} (h : head.Valid src s ctx origin types cursor)
    (rel : full.DelimitedRel src s span items ps stop) (progress : cursor ≤ stop) :
    Tail.Valid src s ctx ⟨head.aligned span, items⟩ origin types ps ∧
      (head.aligned span).start.val ≤ span.stop.val := by
  have start : (head.aligned span).start.val = firstByte origin types ps ∧
      (head.aligned span).start.val ≤ span.stop.val := by
    rw [h.aligned_eq]
    cases pref : origin.afterPrefix types with
    | false =>
      rw [bare_start ps pref, rel.outer]
      exact ⟨rfl, rel.bounds.1⟩
    | true => exact ⟨h.start ps pref, (h.lo pref).trans (progress.trans rel.cursor.le)⟩
  exact ⟨⟨h.context, h.site, start.1, h.typeParameters, rel.inner⟩, start.2⟩

theorem after_parameters_ok (src : reader.Input) (s : full.Parser) (head : Head)
    (span : text.Span) (items : full.Items) :
    after_parameters src s head (.Ok (.Delimited span items)) =
      result src s ⟨head.aligned span, items⟩ span.stop := by
  cases head with
  | mk lead site start anchor values =>
    cases site <;> cases values <;>
      simp [after_parameters, Head.aligned, core.option.Option.is_none]

end seedbed_typescript.parser.driver.callable
