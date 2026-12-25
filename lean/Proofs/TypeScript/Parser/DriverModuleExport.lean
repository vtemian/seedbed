import Proofs.TypeScript.Parser.DriverExportNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_export

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem route_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (typed : Bool) :
    route src t lead pos typed ⦃ next u => delivers src s lead.q
      (Full.reExportRoute src.spec ctx lead.q.pos.val lead.q.depth.val (calls src lead.q)
        lead.start.val pos.val typed first) next u ⦄ := by
  rw [route, Full.reExportRoute, Initial.Context.enter_mode]
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show specTokenKind .LeftBrace = .leftBrace by rfl, show specTokenKind .Star = .star by rfl,
      show specTokenKind x.kind = (specToken x).kind by rfl]
    by_cases hl : (specToken x).kind = .leftBrace
    · simp only [ite_eq_left hl]
      exact names_spec h typed x false hs.symm
    simp only [ite_eq_right hl]
    by_cases hk : (specToken x).kind = .star
    · simp only [ite_eq_left hk]
      exact names_spec h typed x true hs.symm
    simp only [ite_eq_right hk, h.saved]
    exact rollback_spec h.log h.ext

private theorem phase_spec [src.Fresh] (h : Ready src s t lead ctx pos first) :
    phase src t lead pos ⦃ next u => delivers src s lead.q
      (Full.reExportPhase src.spec ctx lead.q.pos.val lead.q.depth.val (calls src lead.q)
        lead.start.val pos.val first) next u ⦄ := by
  rw [phase, Full.reExportPhase]
  have same : Full.importWord src.spec (ctx.enter .exportBody) pos.val .kwType =
      Full.importWord src.spec ctx pos.val .kwType := rfl
  rw [same]
  apply WP.spec_bind (import_token.take_spec src t pos .KwType (.Word lead.q.context)
    ctx h.mode h.ext.2.1 h.context)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwType = .kwType by rfl] at post
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      exact route_spec (h.move more post.1) false
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨h.ext.trans more, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, tr, hit, ⟨_, rfl, _, le, hi⟩, seen⟩ := post
    rw [hit]
    exact route_spec (h.push (tr := tr) more le hi seen) true

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .export_declaration ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_export_declaration _ rfl, Full.reExportReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwExport (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwExport = .kwExport by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;>
      apply Delivers.done <;> refine ⟨ext, ?_⟩
    case Miss => exact ⟨post.1, by rw [post.2]⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, tr, hit, ⟨eq, rfl, lo, _, hi⟩, tokens⟩ := post
    rw [hit]
    simp only [eq]
    have ready : Ready src s t ⟨q, s.log.live, span.start⟩ ctx span.stop tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, lo, hi, tokens⟩
    exact phase_spec ready

end seedbed_typescript.parser.driver.module_export
