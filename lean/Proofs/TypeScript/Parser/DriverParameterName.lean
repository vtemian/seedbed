import Proofs.TypeScript.Parser.DriverParameterMissing
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_binding

open Spec.TypeScript

abbrev lookup (src : reader.Input) (base : Prefix) (ctx : Initial.Context) :=
  Full.parameterLookup ctx
    (read src base.q.depth.val .binding_name ctx base.q.pos.val)
    (read src base.q.depth.val .private_name ctx base.q.pos.val)

variable {src : reader.Input} {s t u : full.Parser} {ctx : Initial.Context}
  {mods : Option (Initial.Items Full.Node)} {dots : Option Full.Node}
  {base : Prefix} {r : Reply}

private theorem lookup_progress {v : Full.Node} {stop : Nat} {tr : Initial.Derivation}
    (hi : base.q.pos.val ≤ src.spec.bytes.length)
    (hit : lookup src base ctx = .hit v stop tr) : base.q.pos.val ≤ stop := by
  unfold lookup Full.parameterLookup at hit
  cases h : read src base.q.depth.val .binding_name ctx base.q.pos.val with
  | hit value q first =>
    rw [h] at hit
    cases hit
    exact (Full.Read.incremental_progress (r := .binding_name) rfl hi h).1.le
  | fail why =>
    rw [h] at hit
    cases why
    case miss =>
      simp only [Initial.choiceReply] at hit
      split at hit
      · exact (Full.Read.incremental_progress (r := .private_name) rfl hi hit).1.le
      · contradiction
    all_goals cases hit

private theorem after_private_spec [src.Fresh] (pos : Nat) (first rest : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src base.q.depth.val)
    (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : base.Valid src.spec s t ctx mods dots)
    (ht : trace.view t.log.entries =
      trace.view s.log.entries ++ first.observed ++ rest.observed)
    (post : dispatch.StagePost (NodeValue src.spec) t r u (lookup src base ctx)) :
    after_private src u base r ⦃ next v => Delivers src (base.q.depth.val + 1)
      (nameResult src s base ctx mods dots pos first rest (lookup src base ctx)) next v ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_private, valid.front.1]
      exact pending_spec h grow (by rw [reply.2]; cases dots <;> rfl)
    | Parse e =>
      cases e <;> simp only [after_private, WP.spec_ok]
      case Miss =>
        rw [reply.2]
        exact missing_spec pos first rest h h32 ih mode grow (valid.grow more)
          (by rw [reply.1]; exact ht)
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; cases dots <;> rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have le := lookup_progress valid.hi hit
    have keep : Full.parameterReadName ctx dots base.q.pos.val (lookup src base ctx) =
        .hit v p.span.stop.val tr := by rw [hit]; cases dots <;> rfl
    rw [after_private, nameResult, keep]
    exact named_spec pos first rest tr h h32 ih mode grow (valid.grow more)
      (p := p) (binding := v) ⟨rfl, span, means⟩ le (by rw [tokens, ht])

private theorem after_name_keep (ne : r ≠ .Err (.Parse .Miss)) :
    after_name src u base r = after_private src u base r := by
  cases probe : base.q.context.type_probe <;>
    simp only [after_name, probe, Bool.false_eq_true, ↓reduceIte]
  cases r with
  | Ok => rfl
  | Err err =>
    cases err with
    | Pending => rfl
    | Parse e => cases e <;> first | rfl | exact False.elim (ne rfl)

theorem binding_name_spec [src.Fresh] (pos : Nat) (first rest : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src base.q.depth.val)
    (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : base.Valid src.spec s t ctx mods dots)
    (ht : trace.view t.log.entries =
      trace.view s.log.entries ++ first.observed ++ rest.observed) :
    Delivers src (base.q.depth.val + 1)
      (nameResult src s base ctx mods dots pos first rest (lookup src base ctx))
      (.Call (.Node .BindingName) base.q (.Parameters (.ParameterName base))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t base.q (.Node .BindingName) ctx rfl hm valid.context ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue src.spec) t r u
    (read src base.q.depth.val .binding_name ctx base.q.pos.val) at post
  rw [resume, resume_parameter]
  by_cases miss : r = .Err (.Parse .Miss)
  case neg =>
    rw [after_name_keep miss]
    exact after_private_spec pos first rest h h32 ih hm ext valid ht
      (post.keep miss (if ctx.flags.typeProbe then
        read src base.q.depth.val .private_name ctx base.q.pos.val else .fail .miss))
  subst r
  obtain ⟨more, tokens, failed⟩ := post
  have mode := hm.trans (congrArg specMode more.1.symm)
  have probe : base.q.context.type_probe = ctx.flags.typeProbe := by rw [valid.context]; rfl
  cases test : ctx.flags.typeProbe with
  | false =>
    simp only [after_name, probe, test, Bool.false_eq_true, ↓reduceIte]
    exact after_private_spec pos first rest h h32 ih hm ext valid ht
      ⟨more, tokens, by rw [lookup, Full.parameterLookup, failed, test]; rfl⟩
  | true =>
    simp only [after_name, probe, test, ↓reduceIte, WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_self _)
      (ih u base.q (.Node .PrivateName) ctx rfl mode valid.context more.2.1)
    intro reply v answer
    rw [resume, resume_parameter]
    refine after_private_spec pos first rest h h32 ih mode (ext.trans more) (valid.grow more)
      (by rw [tokens]; exact ht) ?_
    rw [lookup, Full.parameterLookup, failed, test]
    exact answer

end seedbed_typescript.parser.driver.parameter_binding
