import Proofs.TypeScript.Parser.DriverImportEqualsBinding
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_equals

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem branch_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (x : token.Token)
    (kw : Token) (span : kw.span = ⟨lead.start.val, pos.val⟩)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x)) :
    branch src t lead pos x ⦃ next u => delivers src s lead.q
      (Full.equalsBranch src.spec ctx lead.q.pos.val lead.q.depth.val (calls src lead.q)
        kw (specToken x) pos.val first) next u ⦄ := by
  rw [branch, h.context, clause.read_import_phase_eq src t.mode ctx x h.mode, Std.bind_ok,
    Full.equalsBranch, span]
  cases Full.Read.selectImportPhase src.spec ctx (specToken x) with
  | ordinary =>
    apply WP.spec_mono (binding_spec h false)
    rintro ⟨_, _⟩ result
    exact result.tagged _ _ _
  | deferred =>
    rw [h.saved]
    exact rollback_spec h.log h.ext
  | typeOnly =>
    simp only [full.projectPhase]
    step with trace.Trace.push_entries t.log x h.ext.2.1 as ⟨r, log, post⟩
    rcases post with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, Or.inr
        (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have bounds := (reader.scan_valid hs).1.1.bounds
    have ready := h.push (stop := x.span.stop) (tr := {tokens := [specToken x]})
      (u := {t with log}) (full.Extends.append_log hv ht) bounds.1 bounds.2 (by simp [ht])
    apply WP.spec_mono (binding_spec ready true)
    rintro ⟨_, _⟩ result
    exact result.tagged _ _ _

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .import_equals_declaration ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_import_equals_declaration _ rfl, Full.importEqualsReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (static_import.read_spec src s q ctx hm hc h)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨span, x⟩ := pair
    obtain ⟨⟨kw, next⟩, _, tr, hit, ⟨spanEq, nextEq, stopEq, lo, hi, hs⟩, tokens⟩ := post
    change next = specToken x at nextEq
    subst next
    rw [hit, stopEq]
    have ready : Ready src s t ⟨q, s.log.live, span.start⟩ ctx span.stop tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, lo, hi, tokens⟩
    exact branch_spec ready x kw spanEq hs

end seedbed_typescript.parser.driver.import_equals
