import Proofs.TypeScript.Parser.DriverSourceFrom
import Proofs.TypeScript.Parser.FullModuleChoice
import Spec.TypeScript.Full.ModuleExportRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_export

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem followed_by_as_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (p : Usize) :
    followed_by_as src mode p = ok (match Initial.Doc.Reader.scan ⟨(specMode mode), src.spec.entry⟩ src.spec.bytes p.val .normal
      with | .ok t => t.kind == .kwAs | .error _ => false) := by
  obtain ⟨r, hr, hs⟩ := file.result_of_spec (reader.scan_doc_spec src p .Normal mode)
  simp only [specGoal] at hs
  rw [followed_by_as, hr, Std.bind_ok, ← hs]
  cases r with
  | Err => rfl
  | Ok x =>
    simp only [kind_eq, specScan, show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwAs = .kwAs by rfl]
    by_cases hk : specTokenKind x.kind = .kwAs <;> simp [hk]

private theorem bare_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (typed : Bool) (x : token.Token)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x)) :
    bare src t lead typed x ⦃ next u => delivers src s lead.q
      (Full.reExportStar src.spec ctx lead.q.pos.val lead.q.depth.val (calls src lead.q)
        lead.start.val typed first (specToken x)) next u ⦄ := by
  let hit := match Initial.Doc.Reader.scan ⟨(specMode t.mode), src.spec.entry⟩ src.spec.bytes x.span.stop.val .normal
      with | .ok token => token.kind == TokenKind.kwAs | .error _ => false
  have check : followed_by_as src t.mode x.span.stop = ok hit := followed_by_as_eq _ _ _
  have star : Full.reExportStar src.spec ctx lead.q.pos.val lead.q.depth.val
      (calls src lead.q) lead.start.val typed first (specToken x) =
      if hit then .fail .miss else Initial.markReply .export_declaration "star" lead.q.pos.val
        (Initial.prependReply (first.append {tokens := [specToken x]})
          (Full.sourceFrom src.spec ctx lead.start.val x.span.stop.val lead.q.depth.val
            (.exporting typed none) true (calls src lead.q))) := by
    unfold hit
    rw [← h.mode]
    rfl
  rw [bare, check, Std.bind_ok, star]
  cases hit
  case true =>
    simp only [↓reduceIte, h.saved]
    exact rollback_spec h.log h.ext
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with trace.Trace.push_entries t.log x h.ext.2.1 as ⟨r, log, post⟩
  rcases post with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, Or.inr
      (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
  have bounds := (reader.scan_valid hs).1.1.bounds
  have ready := h.push (stop := x.span.stop) (tr := {tokens := [specToken x]})
    (u := {t with log}) (full.Extends.append_log hv ht) bounds.1 bounds.2 (by simp [ht])
  apply WP.spec_mono (module_source.from_spec (head := ⟨lead, .Export typed none⟩)
    (owner := .exporting typed none) ready (.exporting rfl) true)
  rintro ⟨_, _⟩ result
  exact result.tagged _ _ _

theorem names_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (typed : Bool) (x : token.Token)
    (star : Bool) (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken x)) :
    names src t (lead, pos) (typed, star) x ⦃ next u => delivers src s lead.q
      (Full.reExportNames src.spec ctx lead.q.pos.val lead.q.depth.val (calls src lead.q)
        lead.start.val pos.val typed first (specToken x) star) next u ⦄ := by
  let c := ctx.enter .exportBody
  let q := {lead.q with pos, context := full.project c}
  change (do
    let context ← scope lead.q.context true
    let (r, u) ← clause.read_export_clause src t ⟨pos, lead.q.depth, context⟩
    match r with
    | .Ok n => module_source.«from» src u ⟨lead, .Export typed (some n.id)⟩ n.span.stop star
    | .Err pe =>
      match pe with
      | .Miss => if star then bare src u lead typed x else rollback u lead.saved
      | .Lexical _ => do let k ← failed pe; ok (k, u)
      | .SyntaxError _ => do let k ← failed pe; ok (k, u)
      | .Exhausted => do let k ← failed .Exhausted; ok (k, u)
      | .TooLarge => do let k ← failed .TooLarge; ok (k, u)) ⦃ _ => _ ⦄
  simp only [h.context, scope_eq, Std.bind_ok, Full.reExportNames]
  apply WP.spec_bind (clause.read_export_clause_spec src t q c h.mode rfl h.ext.2.1 h.width)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [q, c] at post
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      cases star
      · simp only [Bool.false_eq_true, ↓reduceIte, h.saved]
        exact rollback_spec h.log (h.ext.trans more)
      · exact bare_spec (h.move more post.1) typed x hs
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨h.ext.trans more, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok item =>
    obtain ⟨v, _, tr, hit, relation, seen⟩ := post
    have bounds := relation.2.2.bounds
    rw [relation.2.1] at bounds
    have ready := h.push (tr := tr) more ((Full.Read.run_hit_le hit).trans relation.1.le)
      bounds.2 seen
    have resolved : full.resolveOptional (full.decode src.spec u.nodes.val)
        (some item.id) = some (some v) := Option.map_eq_some_iff.mpr ⟨_, relation.2.2, rfl⟩
    rw [hit, relation.1]
    apply WP.spec_mono (module_source.from_spec
      (head := ⟨lead, .Export typed (some item.id)⟩) ready (.exporting resolved) star)
    rintro ⟨_, _⟩ result
    exact result.tagged _ _ _

end seedbed_typescript.parser.driver.module_export
