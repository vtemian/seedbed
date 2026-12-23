import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverYieldLex
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.BlockRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.block

open Spec.TypeScript

abbrev Goal (src : Slice U8) (s : full.Parser) (head : Head) (a : Initial.Reply Full.Node) :=
  Delivers src (head.q.depth.val + 1) (nodePost src s a)

private theorem finish_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ids : full.Items) (items : Initial.Items Full.Node) (ctx : Initial.Context)
    (stop : Usize) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : head.q.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (rel : full.ItemsRel (specSource src) t ids items ids.span.stop.val)
    (lo : head.start.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length) :
    finish src t head ids stop ⦃ next u => Goal src s head
      (Initial.prependReply first (Initial.bindReply (Full.blockFollowing (specSource src) ctx stop.val)
        (fun _ q => .hit (Full.blockNode ctx head.start.val stop.val items head.multi) q {}))) next u ⦄ := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (scanner.scan_correct src stop .Normal t.mode)
  simp only [specGoal, ← hm] at hs
  rw [finish, eq, Std.bind_ok, Full.blockFollowing, ← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl, show specTokenKind .Equal = .equal by rfl]
    by_cases hk : specTokenKind x.kind = .equal
    · simp only [ite_eq_left hk, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    simp only [ite_eq_right hk, Initial.bindReply_pure]
    let node : full.Node := ⟨⟨head.start, stop⟩, head.q.context, .Block ids head.multi⟩
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
        some (Full.blockNode ctx head.start.val stop.val items head.multi) := by
      rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
      simp only [node, hc, rel.2]
      rfl
    apply WP.spec_mono (publish_spec ext.2.1 h32 hd (full.decodeNode_span hd))
    rintro ⟨next, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
    · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
    exact Delivers.done ⟨ext.trans more, _, _, first.append {}, rfl, ⟨item, rfl, result⟩,
      by simp [log, ht, Initial.Derivation.append]⟩

theorem close_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ids : full.Items) (items : Initial.Items Full.Node) (ctx : Initial.Context)
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : head.q.context = full.project ctx) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (rel : full.ItemsRel (specSource src) t ids items ids.span.stop.val)
    (lo : head.start.val ≤ ids.span.stop.val) :
    after_list src t head (.Ok (.Items ids)) ⦃ next u => Goal src s head
      (Initial.prependReply first (Full.blockClose (specSource src) ctx head.start.val
        head.multi items ids.span.stop.val)) next u ⦄ := by
  rw [after_list, Full.blockClose]
  apply WP.spec_bind (import_token.take_spec src t ids.span.stop .RightBrace .Required ctx
    hm ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .RightBrace = .rightBrace by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨ext.trans more, post⟩
    all_goals
      refine ⟨ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok span =>
    obtain ⟨right, _, tr, hit, ⟨hs, rfl, _, low, high⟩, seen⟩ := post
    have rightEnd : right.span.stop = span.stop.val := congrArg Span.stop hs
    rw [hit, Full.import_bind_hit, Full.prependReply_append, rightEnd]
    exact finish_spec src s u head ids items ctx span.stop (first.append tr)
      (hm.trans (congrArg specMode more.1.symm)) hc h32 (ext.trans more)
      (by simp [seen, ht, Initial.Derivation.append]) (rel.grow more.2.2.1) (lo.trans low) high

end seedbed_typescript.parser.driver.block
