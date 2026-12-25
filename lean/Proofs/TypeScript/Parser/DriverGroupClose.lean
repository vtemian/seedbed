import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverPublish
import Spec.TypeScript.Full.GroupRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.atom

open Spec.TypeScript

theorem close_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (ctx : Initial.Context)
    (pos depth : Nat) (left : token.Token) (p : cursor.Read) (v : Full.Node)
    (tr : Initial.Derivation) (hm : ctx.mode = specMode t.mode) (h32 : U32.max < Usize.max)
    (ext : full.Extends s t) (lo : left.span.start.val ≤ p.stop.val)
    (means : full.Means src.spec t p.node.id v)
    (tokens : trace.view t.log.entries =
      trace.view s.log.entries ++ (Full.HintReport.atom (specToken left) ++ tr.observed)) :
    close src t ⟨s.log.live, full.project ctx, left.span⟩ p ⦃ next out =>
      Delivers src depth (nodePost src s (Full.groupFinish src.spec ctx pos
        (specToken left) (.hit v p.stop.val tr))) next out ⦄ := by
  unfold close Full.groupFinish
  simp only [Initial.cutReply]
  apply WP.spec_bind (reader.scan_doc_spec src p.stop .Normal t.mode)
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
      show specTokenKind .RightParen = .rightParen by rfl]
    by_cases hr : specTokenKind right.kind = .rightParen
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    have h := ext.2.1
    step with trace.Trace.push_entries t.log right h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h))⟩
    have grow := ext.trans (full.Extends.append_log (s := t) hv ht)
    have bounds := (reader.scan_valid (t := specToken right) hi.symm).1.1.bounds
    let u := { t with log }
    let node : full.Node :=
      ⟨⟨left.span.start, right.span.stop⟩, full.project ctx, .ParenthesizedExpression p.node.id⟩
    let value := Full.Node.group ctx (specSpan node.span) v
    have hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
        node = some value := by
      have span : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ src.spec.bytes.length := ⟨lo.trans bounds.1, bounds.2⟩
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
      have tail := Initial.Derivation.observed_append tr ⟨[specToken right], []⟩
      simp [Initial.Derivation.append] at tail
      simp [same, u, ht, tokens, tail]

end seedbed_typescript.parser.driver.atom
