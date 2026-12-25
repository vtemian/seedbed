import Proofs.TypeScript.Parser.DriverAttributeValue
import Proofs.TypeScript.Parser.FullExportName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.attribute_entry

open Spec.TypeScript

theorem text_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    named.read_export_string src s q ⦃ r out => full.NodePost src.spec s r out
      (Full.attributeText src.spec ctx q.pos.val) ⦄ := by
  apply WP.spec_mono (named.read_export_string_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  refine ⟨ext, ?_⟩
  unfold Full.attributeText
  unfold Full.Read.scan at post
  cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal with
  | error =>
    rw [hs] at post
    exact post
  | ok x =>
    simp only [hs, Full.Leaf.read, show Full.moduleExportString.token = .stringLiteral by rfl] at post
    by_cases hk : x.kind = .stringLiteral
    case neg =>
      simp only [ite_eq_right hk] at post ⊢
      exact post
    simp only [ite_eq_left hk] at post ⊢
    cases r with
    | Err e =>
      cases e
      case TooLarge => exact post
      case Miss => exact False.elim (by cases post.2)
      all_goals cases post
    | Ok item =>
      obtain ⟨_, _, _, hit, rel, tokens⟩ := post
      cases hit
      exact ⟨_, _, _, rfl, rel, tokens⟩

private theorem quoted_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (same : t.log.entries = s.log.entries) :
    quoted src t q s.log.live ⦃ k u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.attributePairReply src.spec ctx q.pos.val
        (expression src ctx q.depth.val) "string" (Full.attributeText src.spec ctx
          q.pos.val))) k u ⦄ := by
  unfold quoted Full.attributePairReply
  apply WP.spec_bind (text_spec src t q ctx (hm.trans (congrArg specMode ext.1.symm))
    hc ext.2.1 h32)
  rintro ⟨r, u⟩ hp
  obtain ⟨more, post⟩ := full.Post.retry ext same hp
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨more, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨key, _, tr, hit, rel, seen⟩ := post
    have advance : q.pos.val ≤ p.span.stop.val := by
      unfold Full.attributeText at hit
      split at hit
      · contradiction
      next item scan =>
        split at hit
        · cases hit
          exact (reader.scan_valid scan).1.1.bounds.1.trans rel.1.le
        · contradiction
    rw [hit, rel.1, Full.import_bind_hit]
    apply WP.spec_mono (colon_spec src s u q ctx p key tr hm hc h h32 ih more advance
      ⟨rfl, rel.2⟩ seen)
    rintro ⟨next, out⟩ result
    exact result.tagged _ _ _

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .attribute_entry ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_attribute_entry _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (keyword_head.read_identifier_or_keyword_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    rw [Full.attributeEntryReply, Full.attributePairReply]
    cases e
    case Miss =>
      rw [post.2]
      exact quoted_spec src s t q ctx hm hc h h32 ih ext post.1
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨key, _, tr, hit, rel, seen⟩ := post
    rw [hit, rel.1, Full.attributeEntry_named]
    apply WP.spec_mono (colon_spec src s t q ctx p key tr hm hc h h32 ih ext
      ((Full.Read.run_hit_le hit).trans rel.1.le) ⟨rfl, rel.2⟩ seen)
    rintro ⟨next, out⟩ result
    exact result.tagged _ _ _

end seedbed_typescript.parser.driver.attribute_entry
