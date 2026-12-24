import Proofs.TypeScript.Parser.DriverBindingFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_element

open Spec.TypeScript

theorem call_name (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (savedDots : Option full.Parsed) (dots : Option Full.Node)
    (first : Initial.Derivation) (pos : Nat)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hd : OptionalNode (specSource src) t savedDots dots)
    (lo : ∀ v, dots = some v → v.span.start ≤ q.pos.val)
    (upper : q.pos.val ≤ (specSource src).length)
    (prior : pos ≤ q.pos.val) (plain : dots = none → t.log.tokens = s.log.tokens) :
    let child := Initial.run (Full.incremental Full.driverRules) (specSource src)
      q.depth.val .binding_name ctx q.pos.val
    Delivers src (q.depth.val + 1) (result src pos s (Full.bindingNameFinish ctx pos dots first
      (if dots.isSome then Initial.cutReply q.pos.val child else child)
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .initializer ctx)))
      (.Call (.Node .BindingName) q (.Bindings (.BindingName q s.log.live savedDots))) t := by
  intro child
  apply Delivers.call (Nat.lt_succ_self _) (ih t q (.Node .BindingName) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u child at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, resume_binding, after_name]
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
        · simp only [resume, resume_binding, after_name, failed, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          exact ⟨grow, tokens.trans (plain rfl), rfl⟩
        · exact False.elim hd
        · exact False.elim hd
        · simp only [resume, resume_binding, after_name, failed, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          exact ⟨grow, rfl⟩
      all_goals
        simp only [resume, resume_binding, after_name, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; cases dots <;> rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .binding_name) rfl upper hit
    have start : (dots.getD v).span.start ≤ stop := by
      cases dots with
      | none =>
        have bound := rel.2.2.bounds.1
        rw [show v.span.stop = stop by rw [rel.2.1, rel.1]; rfl] at bound
        exact bound
      | some rest => exact (lo rest rfl).trans progress.1.le
    have nameHit : (if dots.isSome then Initial.cutReply q.pos.val child else child) =
        .hit v stop tr := by rw [hit]; cases dots <;> rfl
    rw [nameHit, Full.bindingNameFinish, rel.1]
    simp only [resume, resume_binding, after_name, WP.spec_ok]
    let next := { q with pos := p.span.stop }
    have mode := hm.trans (congrArg specMode more.1.symm)
    apply Delivers.call (Nat.lt_succ_self _) (ih.cursorNode (q := next) .Initializer rfl mode hc more.2.1)
    intro value out answer
    simp only [resume, resume_binding]
    refine finish_spec (ctx := ctx) (pos := pos) (dots := dots) (binding := v)
      (next := p.span.stop.val) (first := first.append tr)
      ⟨s.log.live, q.context, savedDots, none, p⟩ h h32 grow rfl hc ?_ (hd.grow more) OptionalNode.none
        ⟨rfl, rel.2⟩ ?_ ?_ ?_ answer
    · simp [tokens, ht, Initial.Derivation.append]
    · exact rel.1 ▸ start
    · exact (prior.trans progress.1.le).trans rel.1.le
    · intro node endPos last ok
      exact (Full.incremental_progress (r := .initializer) rfl (rel.1 ▸ progress.2) ok).1.le

end seedbed_typescript.parser.driver.binding_element
