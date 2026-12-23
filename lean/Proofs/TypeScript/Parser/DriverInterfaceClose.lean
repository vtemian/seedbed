import Proofs.TypeScript.Parser.DriverInterfaceReady
import Spec.TypeScript.Full.ArrayItemsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.interface

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {header : Header} {ctx : Initial.Context}
  {v : Token × Full.Node} {ps : Option Full.Delimited} {pos stop : Nat} {first tr : Initial.Derivation}
  {tail : Tail} {bases : Option (Initial.Items Full.Node)}

theorem close_spec {items : full.Items} {ms : Initial.Items Full.Node}
    (h : Ready src s t tail.header ctx v ps items.span.stop.val first)
    (clauses : Related src t tail.clauses bases)
    (members : full.ItemsRel (specSource src) t items ms items.span.stop.val) :
    close src t tail items ⦃ next out => Delivers src (tail.header.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.interfaceClose
        (specSource src) ctx items.span.stop.val v ps bases ms))) next out ⦄ := by
  rw [close, Full.interfaceClose]
  apply WP.spec_bind (type_close.required_spec src t items.span.stop .RightBrace ctx h.mode h.ext.2.1)
  rintro ⟨r, out⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  simp only [show specTokenKind .RightBrace = .rightBrace by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, last, hit, ⟨value, rfl, advance, bound⟩, seen⟩ := post
    have ready := h.push (tr := last) more advance bound seen
    have key := ready.ident
    have params := ready.params
    have bases' : Related src out tail.clauses bases :=
      full.resolveOptionalItems_grow clauses more.2.2.1
    have current := members.grow more.2.2.1
    unfold Related at params bases'
    unfold full.Means at key
    let n : full.Node :=
      ⟨⟨tail.header.start, ending⟩, tail.header.context,
        .InterfaceDeclaration tail.header.ident tail.header.params tail.clauses items⟩
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) out.nodes.val) n =
        some (Full.interfaceNode ctx v ps bases ms ending.val) := by
      have limits : n.span.start.val ≤ n.span.stop.val ∧
          n.span.stop.val ≤ (specSource src).length := ⟨ready.lo, bound⟩
      rw [full.decodeNode, ite_eq_left limits]
      simp only [n, h.context, key, params, bases', current.2, Full.interfaceNode, h.start,
        specSpan]
      rfl
    have span : (Full.interfaceNode ctx v ps bases ms ending.val).span = specSpan n.span := by
      change (⟨v.1.span.start, ending.val⟩ : Span) = _
      rw [h.start]
      rfl
    rw [hit, Full.import_bind_hit, Full.prependReply_append, value]
    apply WP.spec_mono (driver.publish_spec (s := out) more.2.1 h.width hd span)
    rintro ⟨next, u⟩ ⟨ext, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans ext, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans ext, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
    simp [same, seen, h.tokens, Initial.Derivation.append]

end seedbed_typescript.parser.driver.interface
