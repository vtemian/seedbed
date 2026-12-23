import Proofs.TypeScript.Parser.DriverParameterName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_binding

open Spec.TypeScript
open binding_element (OptionalNode)

private theorem ordinary_eq (k : token.TokenKind) :
    name_role.NameRole.Ordinary.accepts k =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind k)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary k)
  exact eq

private theorem lead_eq (ctx : Initial.Context) (k : token.TokenKind) :
    lead ctx.flags.typeProbe k = ok (Full.parameterLead ctx (specTokenKind k)) := by
  simp only [lead, ordinary_eq, Std.bind_ok, Full.parameterLead]
  cases ctx.flags.typeProbe <;> cases Initial.NameRole.ordinary.accepts (specTokenKind k) <;>
    first | rfl | (cases k <;> rfl)

private theorem after_rest_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (front : parameter.Front) (ctx : Initial.Context) (mods : Option (Initial.Items Full.Node))
    (first rest : Initial.Derivation) (p : full.Parsed) (dots : Full.Node)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ first.tokens ++ rest.tokens)
    (hf : parameter.Front.Valid (specSource src) s t front mods p.span.stop.val)
    (rel : full.NodeRel (specSource src) t p dots p.span.stop.val) :
    after_rest src t q front (.Ok (.Node p)) ⦃ next u => Delivers src (q.depth.val + 1)
      (result src s mods first (Full.parameterContinue (specSource src) (read src q.depth.val)
        ctx q.pos.val (Full.parameterReadHead (specSource src) (read src q.depth.val) ctx q.pos.val
          (.hit dots p.span.stop.val rest)))) next u ⦄ := by
  simp only [after_rest, Full.parameterReadHead]
  apply WP.spec_bind (scanner.scan_correct src p.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    have probe : q.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
    simp only [specScan, probe, lead_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.parameterLead ctx (specTokenKind x.kind) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | true =>
      simp only [↓reduceIte, binding_name, Std.bind_ok, WP.spec_ok]
      have bounds := rel.2.2.bounds
      rw [rel.2.1] at bounds
      let base : Prefix := ⟨front, { q with pos := p.span.stop }, some p⟩
      have valid : base.Valid (specSource src) s t ctx mods (some dots) := by
        refine ⟨hc, hf, OptionalNode.some rel, ?_, bounds.2⟩
        rintro _ eq
        cases eq
        rw [rel.2.1]
        exact bounds.1
      exact binding_name_spec q.pos.val first rest h h32 ih hm ext valid ht

theorem start_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (front : parameter.Front) (ctx : Initial.Context) (mods : Option (Initial.Items Full.Node))
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hf : parameter.Front.Valid (specSource src) s t front mods q.pos.val)
    (bound : q.pos.val ≤ (specSource src).length) :
    start q front ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.prependReply first (Full.parameterBindingReply mods
        (Initial.eval (specSource src) (Initial.run (Full.incremental Full.driverRules)
          (specSource src) q.depth.val) ctx q.pos.val Full.bindingParameter)))) next t ⦄ := by
  rw [Full.eval_bindingParameter, start, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t q (.Node .RestParameter) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src)
      q.depth.val .rest_parameter ctx q.pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_parameter, after_rest, hf.1]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_parameter, after_rest, binding_name, Std.bind_ok, WP.spec_ok]
      case Miss =>
        rw [reply.2]
        let base : Prefix := ⟨front, q, none⟩
        have valid : base.Valid (specSource src) s u ctx mods none :=
          ⟨hc, hf.grow more.2.2.1, OptionalNode.none, by simp, bound⟩
        exact binding_name_spec q.pos.val first {} h h32 ih mode grow valid (by simp [reply.1, ht])
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨dots, _, rest, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .rest_parameter) rfl bound hit
    rw [resume, resume_parameter, hit]
    exact after_rest_spec src s u q front ctx mods first rest p dots mode hc h h32 ih grow
      (by rw [tokens, ht]) (front_advance hf more progress.1.le) ⟨rfl, span, means⟩

end seedbed_typescript.parser.driver.parameter_binding
