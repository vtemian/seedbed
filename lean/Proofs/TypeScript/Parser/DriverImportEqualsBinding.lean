import Proofs.TypeScript.Parser.DriverImportEqualsResult
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_equals

open Spec.TypeScript

open module_statement

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private def SepRel (src : Source) (p : Nat) (_ : full.Parser) (stop : Usize)
    (_ : Token) (q : Nat) := q = stop.val ∧ p ≤ stop.val ∧ stop.val ≤ src.length

private theorem separator_spec (src : Slice U8) (s : full.Parser) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    separator src s pos ⦃ r out => full.Post (SepRel (specSource src) pos.val) s r out
      (Full.equalsMarker (specSource src) ctx pos.val) ⦄ := by
  rw [separator, Full.equalsMarker]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have beq (a b : TokenKind) : decide (a = b) = (a == b) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [specScan, kind_ne, kind_eq, beq, Std.bind_ok, Bool.or_eq_true, beq_iff_eq,
      show specTokenKind .KwFrom = .kwFrom by rfl, show specTokenKind .Comma = .comma by rfl,
      show specTokenKind .Equal = .equal by rfl, show specTokenKind x.kind = (specToken x).kind by rfl]
    by_cases hf : (specToken x).kind = .kwFrom
    · simp [hf]; exact ⟨.refl h, rfl, rfl⟩
    by_cases hc : (specToken x).kind = .comma
    · simp [hf, hc]; exact ⟨.refl h, rfl, rfl⟩
    by_cases eq : (specToken x).kind = .equal
    case neg =>
      simp [hf, hc, eq]
      exact ⟨.refl h, rfl⟩
    simp only [hf, hc, eq, ↓reduceIte, Bool.false_eq_true, or_self]
    step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    exact ⟨full.Extends.append_log hv ht, _, _, _, rfl,
      ⟨rfl, (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds⟩, by simp [ht]⟩

theorem binding_spec (h : Ready src s t lead ctx pos first) (typed : Bool) :
    binding src t lead typed pos ⦃ next u => delivers src s lead.q
      (Initial.prependReply first (Full.equalsName (specSource src) ctx lead.start.val pos.val
        lead.q.depth.val typed (calls src lead.q))) next u ⦄ := by
  rw [binding, Full.equalsName]
  apply WP.spec_bind (primary.parse_identifier_reference_spec src t {lead.q with pos}
    ctx h.mode h.context h.ext.2.1 h.width)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [h.saved, post.2]
      exact rollback_spec h.log grow
    all_goals
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok key =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    have advance := (Initial.run_hit_le hit).trans rel.1.le
    have hi := rel.2.2.bounds
    rw [rel.2.1] at hi
    have ready := h.push (tr := tr) more advance hi.2 tokens
    rw [hit, rel.1, Full.import_bind_hit, Full.prependReply_append]
    apply WP.spec_bind (separator_spec src u key.span.stop ctx ready.mode more.2.1)
    rintro ⟨r, out⟩ ⟨bigger, answer⟩
    cases r with
    | Err e =>
      cases e
      case Miss =>
        rw [h.saved, answer.2]
        exact rollback_spec h.log (grow.trans bigger)
      all_goals
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow.trans bigger, ?_⟩
      case TooLarge => exact answer
      all_goals rw [answer]; rfl
    | Ok stop =>
      obtain ⟨_, _, last, read, ⟨rfl, le, bound⟩, seen⟩ := answer
      rw [read, Full.import_bind_hit, Full.prependReply_append, WP.spec_ok]
      exact call_spec (ready.push (tr := last) bigger le bound seen)
        (rel.2.2.grow bigger.2.2.1) typed

end seedbed_typescript.parser.driver.import_equals
