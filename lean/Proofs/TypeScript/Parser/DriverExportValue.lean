import Proofs.TypeScript.Parser.DriverExportOperand
import Proofs.TypeScript.Parser.FullModifierFollow
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.export_value

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem marker_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (equals : Bool) :
    marker src t lead equals pos ⦃ next u => delivers src s lead.q
      (Initial.prependReply first (Full.exportValueTail src.spec ctx lead.start.val
        pos.val lead.q.depth.val equals (calls src lead.q))) next u ⦄ := by
  let k := if equals then token.TokenKind.Equal else .KwDefault
  let m := if equals then import_token.Mode.Token else .Word lead.q.context
  have valid : m.Valid ctx := by cases equals <;> first | exact h.context | trivial
  rw [marker, Full.exportValueTail, Full.exportMarker]
  have parts : (if equals then ok (lead, token.TokenKind.Equal, import_token.Mode.Token)
      else ok (lead, .KwDefault, .Word lead.q.context)) = ok (lead, k, m) := by cases equals <;> rfl
  rw [parts, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src t pos k m ctx h.mode h.ext.2.1 valid)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      have miss := post.2
      cases equals <;> simp only [k, m, Bool.false_eq_true, ↓reduceIte, import_token.Mode.read,
        show specTokenKind .Equal = .equal by rfl, show specTokenKind .KwDefault = .kwDefault by rfl]
        at miss ⊢
      all_goals
        first
        | rw [show Full.importWord src.spec (ctx.enter .exportBody)
            pos.val .kwDefault = .fail .miss from miss]
        | rw [show Full.importToken src.spec (ctx.enter .exportBody)
            pos.val .equal = .fail .miss from miss]
        rw [h.saved]
        exact rollback_spec h.log grow
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals
      cases equals <;> simp only [k, m, Bool.false_eq_true, ↓reduceIte, import_token.Mode.read,
        show specTokenKind .Equal = .equal by rfl, show specTokenKind .KwDefault = .kwDefault by rfl]
        at post ⊢
      all_goals
        first
        | rw [show Full.importWord src.spec (ctx.enter .exportBody)
            pos.val .kwDefault = _ from post]
        | rw [show Full.importToken src.spec (ctx.enter .exportBody)
            pos.val .equal = _ from post]
        rfl
  | Ok span =>
    obtain ⟨word, _, tr, hit, ⟨_, rfl, _, le, hi⟩, seen⟩ := post
    have ready := h.push (tr := tr) more le hi seen
    cases equals with
    | true =>
      rw [ite_eq_left rfl, show Full.importToken src.spec (ctx.enter .exportBody)
        pos.val .equal = .hit word span.stop.val tr from hit, Full.import_bind_hit,
        Full.prependReply_append]
      simp only [↓reduceIte]
      apply WP.spec_bind (operand_spec ready true)
      intro next done
      rw [WP.spec_ok]
      exact done
    | false =>
      rw [ite_eq_right Bool.false_ne_true, show Full.importWord src.spec (ctx.enter .exportBody)
        pos.val .kwDefault = .hit word span.stop.val tr from hit, Full.import_bind_hit]
      change (do
        let follows ← modifier.read_default_follows src span.stop u.mode
        if follows then rollback u lead.saved else
          let step ← operand lead false span.stop
          ok (step, u)) ⦃ next out => delivers src s lead.q _ next out ⦄
      simp only [modifier.read_default_follows_eq, Std.bind_ok, Initial.Context.enter_mode, ready.mode]
      cases Full.Read.defaultAhead src.spec span.stop.val (specMode u.mode) with
      | true =>
        simp only [↓reduceIte, h.saved]
        exact rollback_spec h.log grow
      | false =>
        have same : Initial.prependReply tr (.hit word span.stop.val {}) =
            .hit word span.stop.val tr := by simp [Initial.prependReply, Initial.Derivation.append]
        simp only [Bool.false_eq_true, ↓reduceIte, same, Full.import_bind_hit,
          Full.prependReply_append]
        apply WP.spec_bind (operand_spec ready false)
        intro next done
        rw [WP.spec_ok]
        exact done

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) (equals : Bool) :
    start src s q equals ⦃ k u => delivers src s q (Full.exportValueReply src.spec ctx
      q.pos.val q.depth.val equals (calls src q)) k u ⦄ := by
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, Full.exportValueReply]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwExport (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwExport = .kwExport by rfl] at post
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
    obtain ⟨_, _, tr, hit, ⟨eq, rfl, lo, _, hi⟩, tokens⟩ := post
    rw [hit, Full.import_bind_hit, eq]
    have ready : Ready src s t ⟨q, s.log.live, kw.start⟩ ctx kw.stop tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, lo, hi, tokens⟩
    apply WP.spec_mono (marker_spec ready equals)
    rintro ⟨next, u⟩ result
    exact result.tagged _ _ _ (by cases equals <;> decide)

theorem assignment_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q true ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .export_assignment ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_export_assignment _ rfl]
  exact start_spec src s q ctx hm hc h h32 ih true

theorem default_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q false ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .export_default ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_export_default _ rfl]
  exact start_spec src s q ctx hm hc h h32 ih false

end seedbed_typescript.parser.driver.export_value
