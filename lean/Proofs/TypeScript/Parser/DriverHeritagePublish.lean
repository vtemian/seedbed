import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverHeritageKind
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.heritage

open Spec.TypeScript

inductive Arguments (src : Source) (s : full.Parser) :
    Option full.Items → Option Full.Delimited → Prop where
  | absent : Arguments src s none none
  | present {items : full.Items} {v : Full.Delimited}
      (h : full.resolveItems src (full.decode src s.nodes.val) items = some v.items) :
      Arguments src s (some items) (some v)

private def wrapper (context : full.Context) (left : full.Parsed) (types : Option full.Items)
    (stop : Usize) : full.Node :=
  ⟨⟨left.span.start, stop⟩, context,
    match types with
    | none => .HeritageBase left.id
    | some items => .ExpressionWithTypeArguments left.id items⟩

private theorem wrap_eq (s : full.Parser) (context : full.Context) (left : full.Parsed)
    (types : Option full.Items) (stop : Usize) :
    wrap s context left types stop = publish s (wrapper context left types stop) := by
  cases types <;> simp only [wrap, Std.bind_ok, wrapper]

variable {src : reader.Input} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {left : full.Parsed} {node : Full.Node} {first : Initial.Derivation}

theorem left_bounds (rel : full.NodeRel src.spec t left node left.span.stop.val) :
    left.span.start.val ≤ left.span.stop.val ∧ left.span.stop.val ≤ src.spec.bytes.length := by
  have bounds := rel.2.2.bounds
  rw [rel.2.1] at bounds
  exact bounds

theorem wrap_spec [src.Fresh] {types : Option full.Items} {args : Option Full.Delimited}
    (stop : Usize) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (hc : q.context = full.project ctx)
    (rel : full.NodeRel src.spec t left node left.span.stop.val)
    (plain : node.kind ≠ .expressionWithTypeArguments)
    (a : Arguments src.spec t types args)
    (lo : left.span.stop.val ≤ stop.val) (hi : stop.val ≤ src.spec.bytes.length)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed) :
    wrap t q.context left types stop ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (.hit (node.heritageBase ctx args stop.val) stop.val first)) next u ⦄ := by
  have span : (node.heritageBase ctx args stop.val).span =
      specSpan (wrapper q.context left types stop).span := by
    rw [Full.Node.heritageBase, ite_eq_right plain, rel.2.1]
    rfl
  have hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      (wrapper q.context left types stop) = some (node.heritageBase ctx args stop.val) := by
    have bounds : (wrapper q.context left types stop).span.start.val ≤
        (wrapper q.context left types stop).span.stop.val ∧
        (wrapper q.context left types stop).span.stop.val ≤ src.spec.bytes.length :=
      ⟨(left_bounds rel).1.trans lo, hi⟩
    have hl := rel.2.2
    unfold full.Means at hl
    rw [full.decodeNode, ite_eq_left bounds, Full.Node.heritageBase, ite_eq_right plain, rel.2.1, hc]
    cases a with
    | absent => simp only [wrapper, hl]; rfl
    | present hv => simp only [wrapper, hl, hv]; rfl
  rw [wrap_eq]
  apply WP.spec_mono (publish_spec ext.2.1 h32 hd span)
  rintro ⟨next, u⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
  exact Delivers.done ⟨ext.trans grow, _, _, _, rfl, ⟨item, rfl, result⟩, by rw [same]; exact ht⟩

end seedbed_typescript.parser.driver.heritage
