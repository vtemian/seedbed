import Proofs.TypeScript.Parser.DriverAmbientBody
import Proofs.TypeScript.Parser.DriverAttributeEntry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.ambient

open Spec.TypeScript

private theorem text_bounds {src : Full.Read.Input} {ctx : Initial.Context} {pos stop : Nat}
    {v : Full.Node} {tr : Initial.Derivation}
    (hit : Full.attributeText src ctx pos = .hit v stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  unfold Full.attributeText at hit
  split at hit
  · contradiction
  next item hs =>
    split at hit
    · cases hit
      exact (reader.scan_valid hs).1.1.bounds
    · contradiction

theorem quoted_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    quoted src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .ambient_module ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_ambient_module _ rfl, Full.ambientReply]
  simp only [quoted, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwModule (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwModule = .kwModule by rfl] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    refine Delivers.tagged _ _ _ ?_
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok kw =>
    obtain ⟨_, _, first, hit, ⟨span, rfl, lo, _, _⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, span]
    have mode := hm.trans (congrArg specMode ext.1.symm)
    apply WP.spec_bind (attribute_entry.text_spec src t {q with pos := kw.stop} ctx
      mode hc ext.2.1 h32)
    rintro ⟨child, u⟩ ⟨more, result⟩
    have grow := ext.trans more
    cases child with
    | Err e =>
      cases e
      case Miss =>
        apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
        rintro log ⟨valid, _, tokens⟩
        simp only [failed, Std.bind_ok]
        erw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by erw [result.2]; rfl⟩
      all_goals
        simp only [failed, Std.bind_ok]
        erw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact result
      all_goals erw [result]; rfl
    | Ok p =>
      obtain ⟨id, _, tr, text, ⟨rfl, _, means⟩, recorded⟩ := result
      have limits := text_bounds text
      let lead : Lead :=
        ⟨{q with pos := p.span.stop}, s.log.live, kw.start, p.id, false⟩
      have ready : Ready src s u lead ctx id (first.append tr) :=
        ⟨hm.trans (congrArg specMode grow.1.symm), hc, h, h32, ih, rfl, grow, means,
          lo.trans limits.1, limits.2, by simp [recorded, seen]⟩
      erw [text, Full.import_bind_hit, Full.prependReply_append]
      apply WP.spec_bind ready.body_spec
      intro k ok
      rw [WP.spec_ok]
      exact Delivers.tagged .ambient_module "quoted" q.pos.val ok

theorem global_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    global src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .global_augmentation ctx q.pos.val)) next u ⦄ := by
  rw [global, Full.run_incremental_global_augmentation _ rfl, Full.globalReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [kind_ne, Std.bind_ok, specScan, trace.Trace.checkpoint,
      show specTokenKind x.kind = (specToken x).kind by rfl,
      show specTokenKind .KwGlobal = .kwGlobal by rfl]
    by_cases key : (specToken x).kind = .kwGlobal
    case neg =>
      simp only [ite_eq_right key, ↓reduceIte, failed, Std.bind_ok]
      erw [WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (primary.read_identifier_reference_spec src s q ctx hm hc h h32)
    rintro ⟨r, t⟩ ⟨ext, post⟩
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
    | Ok p =>
      obtain ⟨id, _, tr, hit, ⟨rfl, span, means⟩, seen⟩ := post
      have limits := means.bounds
      rw [span] at limits
      let lead : Lead :=
        ⟨{q with pos := p.span.stop}, s.log.live, p.span.start, p.id, true⟩
      have ready : Ready src s t lead ctx id tr :=
        ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, means,
          limits.1, limits.2, seen⟩
      rw [hit, Full.import_bind_hit, span]
      apply WP.spec_bind ready.body_spec
      intro k ok
      rw [WP.spec_ok]
      exact Delivers.tagged .global_augmentation "global" q.pos.val ok

end seedbed_typescript.parser.driver.ambient
