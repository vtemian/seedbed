import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.FullItems
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

structure ParenFields (src : Source) (s : full.Parser) (ctx : Initial.Context)
    (start pos : Usize) (modifier : Option full.NodeId) (typeParameters : Option full.Items)
    (parameters : full.Items)
    (result : Option full.NodeId) (marker : full.NodeId) (a : Full.ArrowHead) : Prop where
  startEq : start.val = a.start
  modifiers : ∃ value, full.resolveOptional (full.decode src s.nodes.val) modifier = some value ∧
    value.map (Full.arrowSingleton pos.val) = a.modifiers
  types : full.resolveOptionalItems src (full.decode src s.nodes.val) typeParameters =
    some (a.types.map Full.Delimited.items)
  params : full.ItemsRel src s parameters a.parameters parameters.span.stop.val
  annotation : full.resolveOptional (full.decode src s.nodes.val) result = some a.result
  markerNode : full.Means src s marker (Full.Node.inContext ctx a.marker.span .equalsGreaterThanToken .nil)

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context}
  {start pos : Usize} {modifier result : Option full.NodeId} {typeParameters : Option full.Items}
  {parameters : full.Items}
  {marker : full.NodeId} {a : Full.ArrowHead} {body : full.Parsed} {value : Full.Node}

theorem optional_grow {id : Option full.NodeId} {v : Option Full.Node}
    (h : full.resolveOptional (full.decode src s.nodes.val) id = some v)
    (hp : s.nodes.val <+: t.nodes.val) :
    full.resolveOptional (full.decode src t.nodes.val) id = some v := by
  cases id with
  | none => exact h
  | some i =>
    rw [full.resolveOptional] at h ⊢
    obtain ⟨node, means, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm : full.Means src s i node := means
    exact Option.map_eq_some_iff.mpr ⟨node, hm.grow hp, rfl⟩

theorem ParenFields.grow
    (fields : ParenFields src s ctx start pos modifier typeParameters parameters result marker a)
    (hp : s.nodes.val <+: t.nodes.val) :
    ParenFields src t ctx start pos modifier typeParameters parameters result marker a := by
  obtain ⟨mods, hm, eq⟩ := fields.modifiers
  exact ⟨fields.startEq, ⟨mods, optional_grow hm hp, eq⟩,
    full.resolveOptionalItems_grow fields.types hp, fields.params.grow hp,
    optional_grow fields.annotation hp, fields.markerNode.grow hp⟩

theorem ParenFields.decode
    (fields : ParenFields src s ctx start pos modifier typeParameters parameters result marker a)
    (rel : full.NodeRel src s body value body.span.stop.val) (lo : a.start ≤ body.span.stop.val) :
    full.decodeNode src (full.decode src s.nodes.val)
      ⟨⟨start, body.span.stop⟩, full.project ctx,
        .ParenArrow pos modifier typeParameters parameters result marker body.id⟩ =
      some (a.build ctx value) := by
  obtain ⟨_, span, means⟩ := rel
  have hi := means.bounds.2
  rw [span] at hi
  have bounds : start.val ≤ body.span.stop.val ∧ body.span.stop.val ≤ src.length :=
    ⟨by rw [fields.startEq]; exact lo, hi⟩
  obtain ⟨mods, hm, eq⟩ := fields.modifiers
  have arrow := fields.markerNode
  unfold full.Means at means arrow
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [full.resolveParenArrow, hm, fields.params.2, fields.annotation, arrow, means,
    Full.ArrowHead.build, ← eq, fields.types, ← fields.startEq, span]
  rfl

theorem publish_paren_spec {stop : Usize} (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (fields : ParenFields src s ctx start pos modifier typeParameters parameters result marker a)
    (rel : full.NodeRel src s body value body.span.stop.val) (lo : a.start ≤ body.span.stop.val) :
    body.span.stop.val ≤ stop.val → stop.val ≤ src.length →
    cursor.publish s ⟨⟨start, body.span.stop⟩, full.project ctx,
      .ParenArrow pos modifier typeParameters parameters result marker body.id⟩ stop
      ⦃ next out => cursor.Published src a.start s (a.build ctx value) stop.val next out ⦄ :=
  cursor.publish_spec (pos := a.start) (stop := stop) h h32 (fields.decode rel lo)
    (by rw [Full.ArrowHead.build, rel.2.1, ← fields.startEq]; rfl) lo

end seedbed_typescript.parser.driver.arrow
