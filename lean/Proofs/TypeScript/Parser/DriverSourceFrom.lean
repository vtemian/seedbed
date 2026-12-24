import Proofs.TypeScript.Parser.DriverSourceOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_source

open Spec.TypeScript

open module_statement

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {source : module_source.Source} {v : Full.Node}
  {owner : Full.SourceOwner}

theorem from_spec (h : Ready src s t head.lead ctx pos first)
    (valid : Owner.Valid (specSource src) t head.owner owner) (required : Bool) :
    «from» src t head pos required ⦃ next u => delivers src s head.lead.q
      (Initial.prependReply first (Full.sourceFrom (specSource src) ctx head.lead.start.val
        pos.val head.lead.q.depth.val owner required (calls src head.lead.q))) next u ⦄ := by
  rw [«from», Full.sourceFrom, scope_mode]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [kind_ne, Std.bind_ok, specScan, show specTokenKind .KwFrom = .kwFrom by rfl,
      show specTokenKind x.kind = (specToken x).kind by rfl]
    by_cases hk : (specToken x).kind = .kwFrom
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte]
      cases required
      · exact local_spec (head := head) h valid
      simp only [↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    have same : (Full.moduleScope ctx owner.exported).flags.typeProbe = ctx.flags.typeProbe := by
      cases owner.exported <;> rfl
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, h.context, type_word.invalid_escape_eq,
      Std.bind_ok, same]
    split
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    step with trace.Trace.trace_push_spec t.log x h.ext.2.1 as ⟨r, log, post⟩
    rcases post with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, Or.inr
        (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have bounds := (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds
    have more : full.Extends t {t with log} := full.Extends.append_log hv ht
    have ready := h.push (stop := x.span.stop) (tr := {tokens := [specToken x]})
      more bounds.1 bounds.2 (by simp [ht])
    rw [Full.prependReply_append]
    apply WP.spec_bind (operand_spec (head := head) ready (valid.grow more))
    intro next done
    rw [WP.spec_ok]
    exact done

end seedbed_typescript.parser.driver.module_source
