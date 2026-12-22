import Proofs.TypeScript.Parser.FullPost
import Proofs.TypeScript.Parser.NameRole
import Proofs.TypeScript.Parser.Terminal
import Spec.TypeScript.Full.NameEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.primary

open Spec.TypeScript

private theorem permits_reference_eq (ctx : Initial.Context) (k : token.TokenKind) :
    permits_reference (full.project ctx) k = ok (ctx.permitsReference (specTokenKind k)) := by
  cases ha : ctx.flags.awaitContext <;> cases hy : ctx.flags.yieldContext <;>
    simp [permits_reference, full.project, ha, hy, Initial.Context.permitsReference, kind_eq,
      show specTokenKind .KwAwait = .kwAwait by rfl, show specTokenKind .KwYield = .kwYield by rfl]
  all_goals try split
  all_goals try simp_all
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp_all

private theorem name_hit {s : full.Parser} {src : Source} {t : trace.Trace} {x : token.Token}
    (ctx : Initial.Context) (owner : Rule) (pos : Nat)
    (h32 : U32.max < Usize.max) (hv : t.Valid) (ht : t.tokens = s.log.tokens ++ [x])
    (hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length) :
    full.Parser.push { s with log := t } ⟨x.span, full.project ctx, .Identifier⟩ ⦃ r out =>
      full.NodePost src s r out (.hit (.inContext ctx (specSpan x.span) .identifier (.derived .nil))
        x.span.stop.val ⟨[specToken x], [⟨owner, "name", pos, x.span.stop.val⟩]⟩) ⦄ := by
  have hp : s.log.tokens <+: t.tokens := by rw [ht]; exact List.prefix_append ..
  apply WP.spec_mono (full.Parser.push_spec _ _ h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, hl⟩ | ⟨id, rfl, hi, _, hm, ht', hn⟩)
  · exact ⟨⟨rfl, hv, by simp, hp⟩, Or.inl hl⟩
  · refine ⟨⟨hm, ht' ▸ hv, ?_, ht' ▸ hp⟩, _, _, _, rfl,
      ⟨rfl, rfl, full.Means.identifier hi hn hb⟩, ?_⟩
    · rw [hn]
      exact List.prefix_append ..
    · simp [ht', ht]

private def accepts (ctx : Initial.Context) (role : name_role.NameRole) (reference : Bool) :
    TokenKind → Bool :=
  if reference then fun k => (specNameRole role).accepts k && ctx.permitsReference k
  else (specNameRole role).accepts

private theorem name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (owner : Rule) (role : name_role.NameRole) (reference : Bool)
    (answer : Initial.Reply Full.Node) (hz : q.depth.val = 0 → answer = .fail .exhausted)
    (hp : ∀ d, q.depth.val = d + 1 → answer = Full.nameReply owner ctx q.pos.val
      (accepts ctx role reference) (Initial.scan (specSource src) q.pos.val .normal ctx.mode)) :
    primary.name src s q role reference ⦃ r out => full.NodePost (specSource src) s r out answer ⦄ := by
  unfold primary.name
  split
  next he =>
    rw [WP.spec_ok]
    exact ⟨.refl h, hz (by scalar_tac)⟩
  next he =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hp d hd, hm]
    step as ⟨item, hi⟩
    simp only [specGoal] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      step with name_role.NameRole.accepts_spec role x.kind as ⟨allow, hk⟩
      change allow = (specNameRole role).accepts (specToken x).kind at hk
      subst allow
      by_cases ha : (specNameRole role).accepts (specToken x).kind = true
      · have hb := (Initial.scan_valid (t := specToken x) hi.symm).1
        have hn := Initial.NameRole.accepts_ne_eof ha
        have hlo : x.span.start.val < x.span.stop.val := by simpa [hn] using! hb.2.2
        have hhi : x.span.stop.val ≤ (specSource src).length := hb.1.bounds.2
        have hk' : specTokenKind x.kind = (specToken x).kind := rfl
        cases reference <;> cases hg : ctx.permitsReference (specToken x).kind <;>
          simp only [specScan, Full.nameReply, accepts, ha, hc, permits_reference_eq, hk', hg,
            Std.bind_ok, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        all_goals try exact (by rw [WP.spec_ok]; exact ⟨.refl h, rfl, rfl⟩)
        all_goals
          step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, ht⟩
          rcases ht with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
          · simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            exact ⟨.refl h, Or.inr (hl ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
          · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            exact name_hit ctx owner q.pos.val h32 hv ht ⟨hlo.le, hhi⟩
      · rw [ite_eq_right ha, WP.spec_ok]
        refine ⟨.refl h, rfl, ?_⟩
        cases reference <;> simp [Full.nameReply, accepts, specScan, ha]

theorem parse_binding_identifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_binding_identifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .binding_identifier ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .binding_identifier .Ordinary false
  · intro hd
    simp only [hd, Initial.run, Initial.runFrom_zero]
  · intro d hd
    rw [hd]
    exact Full.run_binding_identifier d

theorem parse_property_identifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_property_identifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .property_identifier ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .property_identifier .Property false
  · intro hd
    simp only [hd, Initial.run, Initial.runFrom_zero]
  · intro d hd
    rw [hd]
    exact Full.run_property_identifier d

theorem parse_identifier_reference_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_identifier_reference src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .identifier_reference ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .identifier_reference .Ordinary true
  · intro hd
    simp only [hd, Initial.run, Initial.runFrom_zero]
  · intro d hd
    rw [hd]
    exact Full.run_identifier_reference d

theorem parse_label_identifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_label_identifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .label_identifier ctx q.pos.val) ⦄ := by
  apply name_spec src s q ctx hm hc h h32 .label_identifier .Ordinary true
  · intro hd
    simp only [hd, Initial.run, Initial.runFrom_zero]
  · intro d hd
    rw [hd]
    exact Full.run_label_identifier d

end seedbed_typescript.parser.primary
