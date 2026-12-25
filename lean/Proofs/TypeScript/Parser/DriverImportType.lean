import Proofs.TypeScript.Parser.DriverImportBody
import Proofs.TypeScript.Parser.DriverHintMark
import Spec.TypeScript.Full.ImportTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_type

open Spec.TypeScript

abbrev body (src : reader.Input) (ctx : Initial.Context) (depth : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth .import_type_body ctx

private theorem after_of_spec (src : reader.Input) [src.Fresh] (s t u : full.Parser) (ctx : Initial.Context)
    (depth pos : Nat) (kw : text.Span) (first : Initial.Derivation) (r : Reply)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (lo : kw.start.val ≤ kw.stop.val) (hi : kw.stop.val ≤ src.spec.bytes.length)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (hp : dispatch.StagePost (NodeValue src.spec) t r u (body src ctx depth kw.stop.val)) :
    after_of u s.log.live kw.start (full.project ctx) r ⦃ next out =>
      Delivers src (depth + 1) (nodePost src s (Initial.markReply .import_type "typeof" pos
        (Initial.prependReply first
        (Initial.bindReply (body src ctx depth kw.stop.val) (fun v stop =>
          .hit (Full.Node.typeOfImport kw.start.val v) stop {}))))) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_of]
      exact pending_spec h grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_of, failed, Std.bind_ok, WP.spec_ok]
      case Miss =>
        apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
        rintro log ⟨valid, _, tokens⟩
        rw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [post.2]; rfl⟩
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, _, means⟩, seen⟩ := post
    have progress := Full.Read.incremental_progress (r := .import_type_body) rfl hi hit
    obtain ⟨start, arg, attrs, qualifier, args, rfl⟩ := Full.importBody_shape hit
    let node : full.Node := ⟨⟨kw.start, p.span.stop⟩, full.project ctx, .TypeOfImport p.id⟩
    let imported := Full.Node.imported ctx ⟨start, p.span.stop.val⟩ arg attrs qualifier args
    have hd : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
        node = some (Full.Node.typeOfImport kw.start.val imported) := by
      have valid : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ src.spec.bytes.length := ⟨lo.trans progress.1.le, progress.2⟩
      unfold full.Means at means
      rw [full.decodeNode, ite_eq_left valid]
      simp only [node, means]
      rfl
    rw [hit, after_of]
    have seg := Full.Read.run_logical (src := src.spec) hi hit
    apply WP.spec_bind (full.signal more seen seg progress.1 .imported "typeof" pos)
    rintro log ⟨there, touched⟩
    have marked := full.signal_suffix ht .imported "typeof" pos p.span.stop.val touched
    apply WP.spec_mono (driver.publish_spec (s := {u with log}) there.2.1 h32 hd rfl)
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨node', rfl, finished⟩)⟩
    · exact Delivers.done ⟨(ext.trans there).trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨(ext.trans there).trans bigger, _, _, _, rfl, ⟨node', rfl, finished⟩, ?_⟩
    rw [same]
    simpa [Initial.Derivation.append, trace.Event.owner] using marked

private theorem prefixed_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    prefixed src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.typeOfImportReply src.spec ctx q.pos.val
        (body src ctx q.depth.val))) k u ⦄ := by
  simp only [prefixed, trace.Trace.checkpoint, Std.bind_ok, Full.typeOfImportReply]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwTypeof (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwTypeof = .kwTypeof by rfl] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok kw =>
    obtain ⟨_, _, first, hit, ⟨span, rfl, lo, _, hi⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, span]
    erw [WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_self _)
      (ih t { q with pos := kw.stop } (.Node .ImportTypeBody) ctx rfl
        (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1)
    intro r u hp
    rw [resume, resume_type, hc]
    exact after_of_spec src s t u ctx q.depth.val q.pos.val kw first r h h32 ext lo hi seen hp

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start q ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .import_type ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_import_type _ rfl, Full.importTypeReply, start, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .ImportTypeBody) ctx rfl hm hc h)
  intro r t hp
  change dispatch.StagePost (NodeValue src.spec) s r t
    (body src ctx q.depth.val q.pos.val) at hp
  simp only [resume, resume_type]
  cases r with
  | Ok x =>
    obtain ⟨ext, v, stop, tr, hit, ⟨p, rfl, rel⟩, seen⟩ := hp
    unfold body at hit
    rw [after_plain, hit]
    apply WP.spec_bind (full.signal_node (k := .import_type_body) (src := src.spec) ext seen rfl hit rel
      .imported "plain" q.pos.val)
    rintro log ⟨grow, changed⟩
    rw [WP.spec_ok]
    apply Delivers.done
    exact ⟨grow, v, stop, _, rfl, ⟨p, rfl, rel.1, rel.2.1, rel.2.2⟩, changed⟩
  | Err err =>
    have tagged := hp.tag_error .import_type "plain" q.pos.val
    cases err
    case Pending =>
      rw [after_plain, WP.spec_ok]
      exact Delivers.done (tagged.keep (by simp) _)
    case Parse e =>
      cases e
      case Miss =>
        obtain ⟨ext, same, miss⟩ := tagged
        rw [miss, Initial.choiceReply, after_plain]
        apply WP.spec_mono (prefixed_spec src t q ctx (hm.trans (congrArg specMode ext.1.symm))
          hc ext.2.1 h32 ih)
        rintro ⟨next, u⟩ result
        exact result.mono fun _ _ post => dispatch.StagePost.retry ext same post
      all_goals
        rw [after_plain, WP.spec_ok]
        exact Delivers.done (tagged.keep (by simp) _)

end seedbed_typescript.parser.driver.import_type
