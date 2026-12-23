import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.ImportAttributesRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_attributes

open Spec.TypeScript

theorem finish_spec (src : Slice U8) (s t : full.Parser) (head : list.Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (assertion multiline : Bool) {depth : Nat} (hm : ctx.mode = specMode t.mode)
    (hc : head.context = full.project ctx) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish src t head assertion multiline ⦃ next u => Delivers src depth (nodePost src s
      (Initial.prependReply first (Full.attributeFinish assertion multiline (specSource src)
        ctx head.start.val items))) next u ⦄ := by
  unfold finish Full.attributeFinish
  have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
  rw [hc, cursor]
  simp only [show (full.project ctx).type_probe = ctx.flags.typeProbe by rfl]
  apply WP.spec_bind (type_close.read_spec src t head.items.span.stop .RightBrace ctx hm
    ext.2.1 valid.rel.bounds.2)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [show specTokenKind .RightBrace = .rightBrace by rfl] at post
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨right, q, last, hit, ⟨endEq, rfl, le, bound⟩, seen⟩ := post
    rw [hit]
    simp only [Full.import_bind_hit, endEq]
    let node : full.Node := ⟨⟨head.start, stop⟩, full.project ctx,
      .ImportAttributes assertion head.items multiline⟩
    let value := Full.Node.inContext ctx (specSpan node.span) .importAttributes
      (.token (Full.attributeWord assertion) (Full.attributeWord_mem assertion)
        (.many items (.flag multiline .nil)))
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
        node = some value := by
      have span : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ (specSource src).length :=
        ⟨(valid.lo.trans valid.rel.bounds.1).trans le, bound⟩
      rw [full.decodeNode, ite_eq_left span]
      simp only [node, (valid.rel.grow more.2.2.1).2]
      rfl
    apply WP.spec_mono (driver.publish_spec (s := u) more.2.1 h32 hd rfl)
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨node', rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨node', rfl, rel⟩, ?_⟩
    simp [same, seen, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.import_attributes
