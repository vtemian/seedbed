import Proofs.TypeScript.Parser.DriverSourceFrom
import Proofs.TypeScript.Parser.DriverStaticImport
import Spec.TypeScript.Full.ModuleImportRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_import

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem allowed_eq (ctx : Initial.Context) (x : token.Token) :
    allowed (full.project ctx) x.kind = ok (Full.sideEffectStart ctx (specToken x)) := by
  have role : name_role.NameRole.Ordinary.accepts x.kind =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind x.kind)) := by
    have toEq {m : Result Bool} {v : Bool} (hr : m ⦃ r => r = v ⦄) : m = ok v := by
      cases m <;> simp_all
    exact toEq (name_role.NameRole.accepts_spec .Ordinary x.kind)
  simp only [allowed, role, primary.permits_reference_eq, kind_ne, Std.bind_ok,
    Full.sideEffectStart, Full.typeParameterName,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .Star = .star by rfl, show specTokenKind .LeftBrace = .leftBrace by rfl]
  cases Initial.NameRole.ordinary.accepts (specTokenKind x.kind) <;>
    cases ctx.permitsReference (specTokenKind x.kind) <;>
    by_cases hs : specTokenKind x.kind = .star <;>
    by_cases hb : specTokenKind x.kind = .leftBrace <;> simp [hs, hb]

private theorem bare_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (x : token.Token)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x)) :
    bare t lead pos x ⦃ next u => delivers src s lead.q
      (Initial.prependReply first (Full.sideEffectSource src.spec ctx lead.start.val
        pos.val lead.q.depth.val (calls src lead.q))) next u ⦄ := by
  simp only [bare, h.context, allowed_eq, Std.bind_ok, Full.sideEffectSource, hs]
  cases Full.sideEffectStart ctx (specToken x)
  · simp only [Bool.false_eq_true, ↓reduceIte, h.saved]
    exact rollback_spec h.log h.ext
  simp only [↓reduceIte]
  apply WP.spec_bind (module_source.operand_spec (head := ⟨lead, .Import none⟩)
    (owner := .importing none) h (.importing rfl))
  intro next done
  rw [WP.spec_ok]
  exact done

theorem direct_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (x : token.Token)
    (kw : Token) (span : kw.span = ⟨lead.start.val, pos.val⟩)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x)) :
    direct src t lead pos x ⦃ next u => delivers src s lead.q
      (Full.importDirect src.spec ctx lead.q.pos.val lead.q.depth.val (calls src lead.q)
        kw (specToken x) pos.val first) next u ⦄ := by
  rw [direct, h.context, clause.read_import_phase_eq src t.mode ctx x h.mode, Std.bind_ok,
    Full.importDirect, span]
  cases Full.Read.selectImportPhase src.spec ctx (specToken x) with
  | ordinary | typeOnly =>
    simp only [full.projectPhase, reduceCtorEq, ↓reduceIte, Std.bind_ok, Bool.false_eq_true]
    apply WP.spec_mono (bare_spec h x hs)
    rintro ⟨_, _⟩ result
    exact result.tagged _ _ _
  | deferred =>
    simp only [full.projectPhase, ↓reduceIte, Std.bind_ok]
    step with trace.Trace.push_entries t.log x h.ext.2.1 as ⟨r, log, post⟩
    rcases post with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, Or.inr
        (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have bounds := (reader.scan_valid hs).1.1.bounds
    have ready := h.push (stop := x.span.stop) (tr := {tokens := [specToken x]})
      (u := {t with log}) (full.Extends.append_log hv ht) bounds.1 bounds.2 (by simp [ht])
    apply WP.spec_bind (reader.scan_doc_spec src x.span.stop .Normal t.mode)
    intro item hn
    simp only [specGoal, ← h.mode] at hn
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨ready.ext, ?_⟩
      rw [Full.sideEffectSource, show (specToken x).span.stop = x.span.stop.val by rfl, ← hn]
      rfl
    | Ok next =>
      apply WP.spec_mono (bare_spec ready next hn.symm)
      rintro ⟨_, _⟩ result
      exact result.tagged _ _ _

end seedbed_typescript.parser.driver.module_import
