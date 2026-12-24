import Proofs.TypeScript.Parser.DriverPropertyTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_property

open Spec.TypeScript
open binding_element (OptionalNode)

private theorem colon_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (savedDots : Option full.Parsed) (dots : Option Full.Node)
    (p : full.Parsed) (v : Full.Node) (first tr : Initial.Derivation) (pos : Nat)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ (first.append tr).tokens)
    (hd : OptionalNode (specSource src) t savedDots dots)
    (hk : full.NodeRel (specSource src) t p v p.span.stop.val)
    (lo : (dots.getD v).span.start ≤ p.span.stop.val) (prior : pos ≤ p.span.stop.val) :
    key src t ⟨q, s.log.live, savedDots⟩ (.Ok (.Node p)) ⦃ next out =>
      Delivers src (q.depth.val + 1) (cursorPost src pos s
        (Full.renamedKey (specSource src) ctx pos dots first (.hit v p.span.stop.val tr)
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .binding_name ctx)
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .initializer ctx)))
        next out ⦄ := by
  simp only [key, Full.renamedKey, Full.propertyColon]
  apply WP.spec_bind (scanner.scan_correct src p.span.stop .Normal t.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok colon =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken colon).kind = specTokenKind colon.kind by rfl,
      show specTokenKind .Colon = .colon by rfl]
    by_cases test : specTokenKind colon.kind = .colon
    case neg =>
      simp only [ite_eq_right test, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    simp only [ite_eq_left test, Bool.false_eq_true, ↓reduceIte, Initial.cutReply]
    step with trace.Trace.trace_push_spec t.log colon ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, tokens⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
    have grow := full.Extends.append_log (s := t) hv tokens
    have bounds := (Initial.scan_valid (t := specToken colon) hi.symm).1.1.bounds
    rw [WP.spec_ok]
    refine call_target src s { t with log } q ctx savedDots dots p v
      ((first.append tr).append {tokens := [specToken colon]}) pos colon.span.stop hm hc h h32 ih
      (ext.trans grow) ?_ (hd.grow grow) (hk.grow grow) (lo.trans bounds.1) (prior.trans bounds.1) bounds.2
    simp [tokens, ht, Initial.Derivation.append]

theorem call_key (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (savedDots : Option full.Parsed) (dots : Option Full.Node)
    (first : Initial.Derivation) (pos : Nat)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hd : OptionalNode (specSource src) t savedDots dots)
    (lo : ∀ v, dots = some v → v.span.start ≤ q.pos.val ∧ q.pos.val ≤ (specSource src).length)
    (prior : pos ≤ q.pos.val) (plain : dots = none → t.log.tokens = s.log.tokens) :
    let child := Initial.run (Full.incremental Full.driverRules) (specSource src)
      q.depth.val .property_name ctx q.pos.val
    Delivers src (q.depth.val + 1) (cursorPost src pos s (Full.renamedKey (specSource src) ctx pos dots first
      (if dots.isSome then Initial.cutReply q.pos.val child else child)
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .binding_name ctx)
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .initializer ctx)))
      (.Call (.Node .PropertyName) q (.Bindings (.PropertyKey ⟨q, s.log.live, savedDots⟩))) t := by
  intro child
  apply Delivers.call (Nat.lt_succ_self _) (ih t q (.Node .PropertyName) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u child at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, resume_binding, key]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      refine ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, ?_⟩
      rw [reply.2]
      cases dots <;> rfl
    | Parse e =>
      cases e
      case Miss =>
        obtain ⟨tokens, miss⟩ := reply
        rw [miss]
        cases savedDots <;> cases dots
        · simp only [resume, resume_binding, key, failed, core.option.Option.is_some, Option.isSome,
            Bool.false_eq_true, ↓reduceIte, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          exact ⟨grow, tokens.trans (plain rfl), rfl⟩
        · exact False.elim hd
        · exact False.elim hd
        · simp only [resume, resume_binding, key, failed, core.option.Option.is_some, Option.isSome,
            ↓reduceIte, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          exact ⟨grow, rfl⟩
      all_goals
        simp only [resume, resume_binding, key, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; cases dots <;> rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := reply
    have start : (dots.getD v).span.start ≤ stop := by
      cases dots with
      | none =>
        have bound := rel.2.2.bounds.1
        rw [show v.span.stop = stop by rw [rel.2.1, rel.1]; rfl] at bound
        exact bound
      | some rest =>
        have range := lo rest rfl
        exact range.1.trans (Full.incremental_progress (r := .property_name) rfl range.2 hit).1.le
    have keyHit : (if dots.isSome then Initial.cutReply q.pos.val child else child) =
        .hit v stop tr := by rw [hit]; cases dots <;> rfl
    rw [keyHit, rel.1]
    simp only [resume, resume_binding]
    exact colon_spec src s u q ctx savedDots dots p v first tr pos
      (hm.trans (congrArg specMode more.1.symm)) hc h h32 ih grow
      (by simp [tokens, ht, Initial.Derivation.append]) (hd.grow more) ⟨rfl, rel.2⟩ (rel.1 ▸ start)
      ((prior.trans (Initial.run_hit_le hit)).trans rel.1.le)

end seedbed_typescript.parser.driver.binding_property
