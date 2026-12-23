import Proofs.TypeScript.Parser.DriverParenAnnotation
import Spec.TypeScript.Full.ParenArrowSpan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.paren_arrow

open Spec.TypeScript

private theorem parameters_eq (head : Head) (ctx : Initial.Context) (pos : Usize)
    (hc : head.lead.q.context = full.project ctx) :
    parameters head pos = ok (.Call (.Delimited .ParenthesizedHead)
      ⟨pos, head.lead.q.depth, full.project (Full.parenScope ctx head.lead.is_async)⟩
      (.ParenArrow (.Parameters head))) := by
  simp only [parameters, hc]
  cases head.lead.is_async <;> rfl

theorem parameters_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (first : Token) (mods : Option (Initial.Items Full.Node)) (types : Option Full.Delimited)
    (pos : Usize) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : head.lead.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.lead.q.depth.val)
    (saved : head.lead.saved = s.log.live) (ext : full.Extends s t)
    (start : head.start.val = first.span.start)
    (modifiers : ∃ value, full.resolveOptional (full.decode (specSource src) t.nodes.val)
      head.modifier = some value ∧ value.map (Full.arrowSingleton head.lead.q.pos.val) = mods)
    (resolvedTypes : full.resolveOptionalItems (specSource src) (full.decode (specSource src) t.nodes.val)
      head.type_parameters = some (types.map Full.Delimited.items))
    (seen : ∃ left, Initial.scan (specSource src) pos.val .normal ctx.mode = .ok left ∧
      left.kind = .leftParen ∧ first.span.start ≤ left.span.start)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    let call := Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val
    parameters head pos ⦃ next => Delivers src (head.lead.q.depth.val + 1) (cursorPost src first.span.start s
      (Full.parenAfterHead (specSource src) ctx head.lead.q.pos.val call head.lead.is_async
        head.lead.definite (Initial.prependReply tr (Initial.bindReply
          (call .parenthesized_head (Full.parenScope ctx head.lead.is_async) pos.val)
          (Full.parenAfterList (specSource src) ctx call first mods types))))) next t ⦄ := by
  intro call
  rw [parameters_eq head ctx pos hc, WP.spec_ok]
  let scope := Full.parenScope ctx head.lead.is_async
  let child : full.Request := ⟨pos, head.lead.q.depth, full.project scope⟩
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Delimited .ParenthesizedHead) scope rfl hm rfl ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
    (call .parenthesized_head scope pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  change driver.resume src u (.ParenArrow (.Parameters head)) r ⦃ next out => Delivers src (head.lead.q.depth.val + 1) (cursorPost src first.span.start s
    (afterHead src ctx head (Initial.prependReply tr (Initial.bindReply
      (call .parenthesized_head scope pos.val)
      (Full.parenAfterList (specSource src) ctx call first mods types))))) next out ⦄
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume, reply.2, Initial.bindReply, Initial.prependReply]
      exact reject_spec h grow saved rfl
    | Parse e =>
      cases e <;> simp only [driver.resume, resume]
      case TooLarge => exact reject_large grow reply
      case Miss =>
        rw [reply.2]
        exact reject_spec h grow saved rfl
      all_goals
        rw [reply]
        exact reject_spec h grow saved rfl
  | Ok value =>
    obtain ⟨ps, stop, last, hit, ⟨span, params, rfl, rel⟩, ht⟩ := reply
    obtain ⟨left, hs, _, lo⟩ := seen
    have beginEq := Full.parenthesized_start (ctx := scope) hs hit
    rw [rel.outer] at beginEq
    have hb : first.span.start ≤ span.stop.val := lo.trans (beginEq.ge.trans rel.bounds.1)
    have mode := hm.trans (congrArg specMode more.1.symm)
    obtain ⟨v, hm, eq⟩ := modifiers
    have ready : Ready src s u head ctx first mods types span.stop (tr.append last) :=
      ⟨mode, hc, h, h32, ih, saved, grow, start, ⟨v, arrow.optional_grow hm more.2.2.1, eq⟩,
        full.resolveOptionalItems_grow resolvedTypes more.2.2.1, ⟨hb, rel.bound⟩,
        by simp [ht, tokens, Initial.Derivation.append]⟩
    rw [hit, rel.cursor, bind_hit, Full.prependReply_append]
    simp only [driver.resume, resume]
    apply WP.spec_bind (annotation_spec (ps := ps) ready rel.inner)
    intro next done
    rw [WP.spec_ok]
    exact done

end seedbed_typescript.parser.driver.paren_arrow
