import Proofs.TypeScript.Parser.DriverTypeParameterConstraint
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter

open Spec.TypeScript

private theorem bound_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (front : Full.TypeParamLead) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : head.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.q.depth.val)
    (ext : full.Extends s t) (saved : head.saved = s.log.live)
    (valid : type_parameter_name.Valid src.spec t head.lead front head.lead.stop.val)
    (ht : seedbed_typescript.trace.view t.log.entries = seedbed_typescript.trace.view s.log.entries ++ first.observed) :
    bound src t head ⦃ next u => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.typeParamBound src.spec
        ctx front head.lead.stop.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec head.q.depth.val))))
      next u ⦄ := by
  unfold bound Full.typeParamBound
  step with reader.scan_doc_spec src head.lead.stop .Normal t.mode as ⟨r, hs⟩
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok keyword =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken keyword).kind = specTokenKind keyword.kind by rfl,
      show specTokenKind .KwExtends = .kwExtends by rfl]
    by_cases hk : specTokenKind keyword.kind = .kwExtends
    · simp only [ite_eq_left hk]
      exact constraint_spec src s t head ctx front first keyword hm hc h h32 ih ext saved valid ht hs.symm
    simp only [ite_eq_right hk]
    exact complete_spec src s t head ctx front none none none head.lead.stop keyword first
      hm hc h h32 ih ext saved valid rfl rfl valid.bounds.1 valid.bounds.2 ht hs.symm

private theorem bind_front (x : Full.TypeParamLead) (p : Nat) (trace : Initial.Derivation)
    (next : Full.TypeParamLead → Nat → Initial.Reply Full.Node) :
    Initial.bindReply (.hit x p trace) next = Initial.prependReply trace (next x p) := by
  cases eq : next x p <;> simp [Initial.bindReply, eq, Initial.prependReply]

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_parameter ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_type_parameter _ rfl]
  unfold start
  step as ⟨saved, eq⟩
  subst saved
  step with type_parameter_name.read_spec src s q ctx hm hc h h32 as ⟨r, t, answer⟩
  obtain ⟨ext, post⟩ := answer
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok lead =>
    obtain ⟨front, stop, first, hit, valid, ht⟩ := post
    have stopEq := valid.cursor
    subst stop
    rw [hit, bind_front, Full.typeParamTail_eq front]
    exact bound_spec src s t ⟨s.log.live, q, lead⟩ ctx front first
      (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext rfl valid ht

end seedbed_typescript.parser.driver.type_parameter
