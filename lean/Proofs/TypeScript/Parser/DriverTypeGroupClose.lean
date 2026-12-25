import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.ParenthesizedTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_group

open Spec.TypeScript

theorem close_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (ctx : Initial.Context)
    (pos depth : Nat) (left : token.Token) (p : cursor.Read) (v : Full.Node)
    (tr : Initial.Derivation) (hm : ctx.mode = specMode t.mode) (h32 : U32.max < Usize.max)
    (ext : full.Extends s t) (lo : left.span.start.val ≤ p.stop.val)
    (hi : p.stop.val ≤ src.spec.bytes.length) (means : full.Means src.spec t p.node.id v)
    (tokens : trace.view t.log.entries =
      trace.view s.log.entries ++ (Full.HintReport.atom (specToken left) ++ tr.observed)) :
    close src t ⟨s.log.live, full.project ctx, left.span⟩ p ⦃ next out =>
      Delivers src depth (nodePost src s (Full.typeGroupFinish src.spec ctx pos
        (specToken left) (.hit v p.stop.val tr))) next out ⦄ := by
  unfold close Full.typeGroupFinish
  simp only [Initial.cutReply, show (full.project ctx).type_probe = ctx.flags.typeProbe by rfl]
  apply WP.spec_bind (type_close.read_spec src t p.stop .RightParen ctx hm ext.2.1 hi)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [show specTokenKind .RightParen = .rightParen by rfl] at post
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
    simp only [endEq]
    let node : full.Node :=
      ⟨⟨left.span.start, stop⟩, full.project ctx, .ParenthesizedType p.node.id⟩
    let value := Full.Node.inContext ctx (specSpan node.span) .parenthesizedType (.child v .nil)
    have hd : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
        node = some value := by
      have span : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ src.spec.bytes.length := ⟨lo.trans le, bound⟩
      have child := means.grow more.2.2.1
      unfold full.Means at child
      rw [full.decodeNode, ite_eq_left span]
      simp only [node, child]
      rfl
    apply WP.spec_mono (driver.publish_spec (s := u) more.2.1 h32 hd rfl)
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨node', rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨node', rfl, rel⟩, ?_⟩
    simp [same, seen, tokens]

end seedbed_typescript.parser.driver.type_group
