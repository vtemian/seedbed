import Proofs.TypeScript.Parser.DriverFunctionName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.functions

open Spec.TypeScript


open function_signature

def Lead.modifiers (l : Lead) (ctx : Initial.Context) :=
  full.functionModifiers (full.project (l.inner ctx)) l.q.pos l.modifier

abbrev starAt (src : Slice U8) (l : Lead) (ctx : Initial.Context) (pos : Usize) :=
  Full.functionStarRead (specSource src) ctx l.q.pos.val l.q.depth.val
    (calls src l.q) l.expression l.isAsync l.start.val (l.modifiers ctx) pos.val

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context}
  {l : Lead} {pos : Usize} {first : Initial.Derivation}

theorem star_spec (h : Ready src s t l ctx pos first) :
    star src t l pos ⦃ next u => delivers src s l.q
      (Initial.prependReply first (starAt src l ctx pos)) next u ⦄ := by
  rw [star, starAt, Full.functionStarRead]
  dsimp only
  rw [Full.importToken]
  have hm : (if l.expression then ctx.enter .expression else ctx).mode = specMode t.mode := by
    split <;> exact h.mode
  have noneSpec := tagged_name (n := ⟨l, none, pos⟩) h
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [specScan]
    apply WP.spec_bind noneSpec
    intro k done
    rw [WP.spec_ok]
    exact done
  | Ok x =>
    have bounds := (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Star = .star by rfl]
    by_cases hit : specTokenKind x.kind = .star
    case neg =>
      simp only [ite_eq_right hit, ↓reduceIte]
      apply WP.spec_bind noneSpec
      intro k done
      rw [WP.spec_ok]
      exact done
    simp only [ite_eq_left hit, ↓reduceIte, Full.prependReply_append]
    step with trace.Trace.trace_push_spec t.log x h.ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, top⟩ | ⟨rfl, hv, _, seen⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext,
        Or.inr (top ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have more : full.Extends t {t with log} := full.Extends.append_log hv seen
    have ready : Ready src s {t with log} l ctx x.span.stop
        (first.append {tokens := [specToken x]}) :=
      ⟨h.mode, h.context, h.log, h.width, h.children, h.saved, h.ext.trans more,
        h.lo.trans bounds.1, by simp [seen, h.tokens, Initial.Derivation.append],
        by simp [Initial.Derivation.append, h.unmarked]⟩
    apply WP.spec_bind (tagged_name (n := ⟨l, some x.span, x.span.stop⟩) ready)
    intro k done
    rw [WP.spec_ok]
    exact done

end seedbed_typescript.parser.driver.functions
