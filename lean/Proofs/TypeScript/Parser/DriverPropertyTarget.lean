import Proofs.TypeScript.Parser.DriverBindingFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_property

open Spec.TypeScript
open binding_element (OptionalNode)

theorem init_eq (head : Head) (key : Option full.Parsed) (binding : full.Parsed) :
    init head key binding = ok (.Call (.Node .Initializer) { head.child with pos := binding.span.stop }
      (.Bindings (.BindingInit ⟨head.saved, head.child.context, head.dots, key, binding⟩))) := rfl

theorem call_init (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (savedDots : Option full.Parsed) (dots : Option Full.Node)
    (savedKey : Option full.Parsed) (key : Option Full.Node) (binding : full.Parsed) (v : Full.Node)
    (first : Initial.Derivation) (pos : Nat)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hd : OptionalNode (specSource src) t savedDots dots)
    (hk : OptionalNode (specSource src) t savedKey key)
    (hn : full.NodeRel (specSource src) t binding v binding.span.stop.val)
    (lo : (dots.getD (key.getD v)).span.start ≤ binding.span.stop.val)
    (prior : pos ≤ binding.span.stop.val) (upper : binding.span.stop.val ≤ (specSource src).length) :
    Delivers src (q.depth.val + 1) (cursorPost src pos s (Full.propertyFinish ctx pos dots key v
      binding.span.stop.val first (Initial.run (Full.incremental Full.driverRules) (specSource src)
        q.depth.val .initializer ctx binding.span.stop.val)))
      (.Call (.Node .Initializer) { q with pos := binding.span.stop }
        (.Bindings (.BindingInit ⟨s.log.live, q.context, savedDots, savedKey, binding⟩))) t := by
  let child := { q with pos := binding.span.stop }
  apply Delivers.call (Nat.lt_succ_self _) (ih.cursorNode (q := child) .Initializer rfl hm hc ext.2.1)
  intro r u post
  simp only [resume, resume_binding]
  refine binding_element.property_finish_spec (ctx := ctx) (pos := pos) (dots := dots)
    (key := key) (binding := v) (next := binding.span.stop.val) (first := first)
    ⟨s.log.live, q.context, savedDots, savedKey, binding⟩ h h32 ext rfl hc ht hd hk hn lo prior ?_ post
  intro node stop last hit
  exact (Full.incremental_progress (r := .initializer) rfl upper hit).1.le

theorem call_target (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (savedDots : Option full.Parsed) (dots : Option Full.Node)
    (key : full.Parsed) (v : Full.Node) (first : Initial.Derivation) (pos : Nat) (offset : Usize)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hd : OptionalNode (specSource src) t savedDots dots)
    (hk : full.NodeRel (specSource src) t key v key.span.stop.val)
    (lo : (dots.getD v).span.start ≤ offset.val)
    (prior : pos ≤ offset.val) (upper : offset.val ≤ (specSource src).length) :
    let child := Initial.run (Full.incremental Full.driverRules) (specSource src)
      q.depth.val .binding_name ctx offset.val
    Delivers src (q.depth.val + 1) (cursorPost src pos s (Full.renamedTarget ctx pos dots v first
      offset.val child
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .initializer ctx)))
      (.Call (.Node .BindingName) { q with pos := offset }
        (.Bindings (.PropertyTarget ⟨q, s.log.live, savedDots⟩ key offset))) t := by
  intro child
  let request := { q with pos := offset }
  apply Delivers.call (Nat.lt_succ_self _) (ih t request (.Node .BindingName) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u child at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, resume_binding, target]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss =>
        simp only [resume, resume_binding, target, failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨grow, by rw [reply.2]; rfl⟩
      all_goals
        simp only [resume, resume_binding, target, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨node, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .binding_name) rfl upper hit
    have mode := hm.trans (congrArg specMode more.1.symm)
    rw [hit, rel.1]
    simp only [resume, resume_binding, target, init_eq, Std.bind_ok, WP.spec_ok]
    exact call_init src s u q ctx savedDots dots (some key) (some v) p node (first.append tr)
      pos mode hc h h32 ih grow (by simp [tokens, ht, Initial.Derivation.append])
      (hd.grow more) (OptionalNode.some (hk.grow more)) ⟨rfl, rel.2⟩
      (rel.1 ▸ lo.trans progress.1.le) ((prior.trans progress.1.le).trans rel.1.le) (rel.1 ▸ progress.2)

end seedbed_typescript.parser.driver.binding_property
