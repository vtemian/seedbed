import Proofs.TypeScript.Parser.DriverPropertyKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_property

open Spec.TypeScript
open binding_element (OptionalNode)

theorem call_shorthand (src : Slice U8) (s t : full.Parser) (q : full.Request)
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
    let ident := Initial.run (Full.incremental Full.driverRules) (specSource src)
      q.depth.val .binding_identifier ctx q.pos.val
    Delivers src (q.depth.val + 1) (cursorPost src pos s (Full.propertyChoice (specSource src) ctx pos dots
      first ident (if dots.isSome then Initial.cutReply q.pos.val child else child)
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .binding_name ctx)
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .initializer ctx)))
      (.Call (.Node .BindingIdentifier) q (.Bindings (.Shorthand ⟨q, s.log.live, savedDots⟩ t.log.live))) t := by
  intro child ident
  apply Delivers.call (Nat.lt_succ_self _) (ih t q (.Node .BindingIdentifier) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u ident at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, resume_binding, shorthand]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, resume_binding, shorthand, renamed, Std.bind_ok, WP.spec_ok]
      case Miss =>
        obtain ⟨tokens, miss⟩ := reply
        rw [miss, Full.propertyChoice]
        exact call_key src s u q ctx savedDots dots first pos mode hc h h32 ih grow
          (by rw [tokens]; exact ht) (hd.grow more) lo prior (fun eq => tokens.trans (plain eq))
      case TooLarge =>
        apply Delivers.done
        exact ⟨grow, reply⟩
      all_goals
        apply Delivers.done
        exact ⟨grow, by rw [reply]; rfl⟩
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := reply
    have bounds := rel.2.2.bounds
    rw [show v.span.stop = p.span.stop.val from congrArg Span.stop rel.2.1] at bounds
    have start : (dots.getD v).span.start ≤ p.span.stop.val := by
      cases dots with
      | none => exact bounds.1
      | some rest =>
        have range := lo rest rfl
        have progress := Full.incremental_progress (r := .binding_identifier) rfl range.2 hit
        exact range.1.trans (rel.1 ▸ progress.1.le)
    have finish := call_init src s u q ctx savedDots dots none none p v (first.append tr) pos
      mode hc h h32 ih grow (by simp [tokens, ht, Initial.Derivation.append]) (hd.grow more)
      OptionalNode.none ⟨rfl, rel.2⟩ start ((prior.trans (Initial.run_hit_le hit)).trans rel.1.le) bounds.2
    rw [hit, rel.1, Full.propertyChoice, Full.hasPropertyColon]
    simp only [resume, resume_binding, shorthand]
    apply WP.spec_bind (scanner.scan_correct src p.span.stop .Normal u.mode)
    intro item hi
    simp only [specGoal, ← mode] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [specScan, Bool.false_eq_true, ↓reduceIte, init_eq, Std.bind_ok, WP.spec_ok]
      exact finish
    | Ok colon =>
      simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq, beq_iff_eq,
        show (specToken colon).kind = specTokenKind colon.kind by rfl,
        show specTokenKind .Colon = .colon by rfl]
      by_cases test : specTokenKind colon.kind = .colon
      case neg =>
        simp only [ite_eq_right test, init_eq, Std.bind_ok, WP.spec_ok]
        exact finish
      simp only [ite_eq_left test]
      apply WP.spec_bind (trace.Trace.rollback ext.2.1 more.2.1 more.2.2.2)
      rintro log ⟨valid, _, original⟩
      simp only [renamed, Std.bind_ok, WP.spec_ok]
      have back : full.Extends t { u with log } := ⟨more.1, valid, more.2.2.1, by simp [original]⟩
      exact call_key src s { u with log } q ctx savedDots dots first pos mode hc h h32 ih
        (ext.trans back) (by simp [original, ht]) (hd.grow back) lo prior
          (fun eq => original.trans (plain eq))

end seedbed_typescript.parser.driver.binding_property
