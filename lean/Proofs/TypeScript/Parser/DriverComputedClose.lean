import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverPublish
import Spec.TypeScript.Full.ComputedNameRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.key

open Spec.TypeScript

theorem close_spec (src : Slice U8) (s t : full.Parser) (ctx : Initial.Context)
    (pos depth : Nat) (left : token.Token) (p : full.Parsed) (v : Full.Node)
    (tr : Initial.Derivation) (hm : ctx.mode = specMode t.mode) (h32 : U32.max < Usize.max)
    (ext : full.Extends s t) (lo : left.span.start.val ≤ p.span.stop.val)
    (means : full.Means (specSource src) t p.id v)
    (tokens : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ (specToken left :: tr.tokens)) :
    close src t ⟨s.log.live, full.project ctx, left.span⟩ p ⦃ next out =>
      Delivers src depth (nodePost src s (Full.computedNameFinish (specSource src) ctx pos
        (specToken left) (.hit v p.span.stop.val tr))) next out ⦄ := by
  unfold close Full.computedNameFinish
  simp only [Initial.cutReply]
  apply WP.spec_bind (scanner.scan_correct src p.span.stop .Normal t.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .RightBracket = .rightBracket by rfl]
    by_cases hr : specTokenKind right.kind = .rightBracket
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    have h := ext.2.1
    step with trace.Trace.trace_push_spec t.log right h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h))⟩
    have grow := ext.trans (full.Extends.append_log (s := t) hv ht)
    have bounds := (Initial.scan_valid (t := specToken right) hi.symm).1.1.bounds
    let u := { t with log }
    let node : full.Node :=
      ⟨⟨left.span.start, right.span.stop⟩, full.project ctx, .ComputedPropertyName p.id⟩
    let value := Full.Node.inContext ctx (specSpan node.span) .computedPropertyName (.child v .nil)
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
        node = some value := by
      have span : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ (specSource src).length := ⟨lo.trans bounds.1, bounds.2⟩
      unfold full.Means at means
      rw [full.decodeNode, ite_eq_left span]
      simp only [node, means]
      rfl
    apply WP.spec_mono (driver.publish_spec (s := u) hv h32 hd rfl)
    rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨q, rfl, rel⟩)⟩
    · apply Delivers.done
      exact ⟨grow.trans more, Or.inl size⟩
    · apply Delivers.done
      refine ⟨grow.trans more, _, _, _, rfl, ⟨q, rfl, rel⟩, ?_⟩
      simp [same, u, ht, tokens]

end seedbed_typescript.parser.driver.key
