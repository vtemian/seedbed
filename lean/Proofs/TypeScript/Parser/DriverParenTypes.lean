import Proofs.TypeScript.Parser.DriverParenParameters
import Spec.TypeScript.Full.GenericArrowSpan
import Spec.TypeScript.Full.ModifierListEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.paren_arrow

open Spec.TypeScript

private theorem after_types_spec {src : Slice U8} {s t : full.Parser} (head : Head)
    (items : full.Items) {ctx : Initial.Context} {first : Token}
    {mods : Option (Initial.Items Full.Node)} {types : Full.Delimited}
    {pos : Usize} {tr : Initial.Derivation}
    (ready : Ready src s t { head with type_parameters := some items } ctx first mods
      (some types) pos tr) :
    after_types src t head items pos ⦃ next u => Delivers src (head.lead.q.depth.val + 1)
      (cursorPost src first.span.start s (afterHead src ctx head (Initial.prependReply tr
        (Full.parenAfterTypes (specSource src) ctx head.lead.is_async (calls src head)
          first mods (some types) pos.val)))) next u ⦄ := by
  simp only [after_types, Full.parenAfterTypes, Full.parenParameters]
  step as ⟨r, hs⟩
  simp only [specGoal, ← ready.mode] at hs
  rw [← hs]
  cases r with
  | Err =>
    simp only [specScan, Initial.bindReply, Initial.prependReply]
    exact reject_spec ready.valid ready.ext ready.saved rfl
  | Ok x =>
    have seen : Initial.scan (specSource src) pos.val .normal ctx.mode = .ok (specToken x) := hs.symm
    have after := Full.leading_bound (s := (specToken x).span)
      (ss := (specToken x).leading.map Trivia.span) (Initial.scan_valid seen).1.1
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases hk : specTokenKind x.kind = .leftParen
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, Initial.bindReply, Initial.prependReply]
      exact reject_spec ready.valid ready.ext ready.saved rfl
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (parameters_spec src s t { head with type_parameters := some items } ctx
      first mods (some types) pos tr ready.mode ready.context ready.valid ready.wide
      ready.children ready.saved ready.ext ready.start ready.modifiers ready.resolvedTypes
      ⟨specToken x, seen, hk, ready.bounds.1.trans after⟩ ready.tokens)
    intro next done
    rw [WP.spec_ok]
    exact done

theorem before_types_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (first : Token) (mods : Option (Initial.Items Full.Node)) (pos : Usize) (tr : Initial.Derivation)
    (generic : Bool) (hm : ctx.mode = specMode t.mode) (hc : head.lead.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.lead.q.depth.val)
    (saved : head.lead.saved = s.log.live) (ext : full.Extends s t)
    (start : head.start.val = first.span.start)
    (modifiers : ∃ value, full.resolveOptional (full.decode (specSource src) t.nodes.val)
      head.modifier = some value ∧ value.map (Full.arrowSingleton head.lead.q.pos.val) = mods)
    (seen : ∃ left, Initial.scan (specSource src) pos.val .normal ctx.mode = .ok left ∧
      left.kind = (if generic then .less else .leftParen) ∧ first.span.start ≤ left.span.start)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens)
    (hnone : head.type_parameters = none) :
    let call := Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val
    before_types head pos generic ⦃ next => Delivers src (head.lead.q.depth.val + 1) (cursorPost src first.span.start s
      (Full.parenAfterHead (specSource src) ctx head.lead.q.pos.val call head.lead.is_async
        head.lead.definite (Initial.prependReply tr (Full.parenBeforeTypes (specSource src)
          ctx head.lead.is_async generic call first mods pos.val)))) next t ⦄ := by
  intro call
  obtain ⟨left, hs, kind, lo⟩ := seen
  cases generic
  case false =>
    change left.kind = .leftParen at kind
    simp only [before_types, Full.parenBeforeTypes, Bool.false_eq_true, ↓reduceIte,
      Full.parenAfterTypes, Full.parenParameters, hs, ite_eq_left kind]
    exact parameters_spec src s t head ctx first mods none pos tr hm hc h h32 ih saved ext start
      modifiers (by rw [hnone]; rfl) ⟨left, hs, kind, lo⟩ tokens
  simp only [before_types, Full.parenBeforeTypes, ↓reduceIte, WP.spec_ok]
  let child := { head.lead.q with pos }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Delimited .GenericArrowHead) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
    (call .generic_arrow_head ctx pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  change driver.resume src u (.ParenArrow (.Types head)) r ⦃ next out =>
    Delivers src (head.lead.q.depth.val + 1) (cursorPost src first.span.start s
      (afterHead src ctx head (Initial.prependReply tr (Initial.bindReply
        (call .generic_arrow_head ctx pos.val) (fun types next =>
          Full.parenAfterTypes (specSource src) ctx head.lead.is_async call first mods
            (some types) next))))) next out ⦄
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
    obtain ⟨types, stop, last, hit, ⟨span, items, rfl, rel⟩, ht⟩ := reply
    have beginEq := Full.generic_head_start (ctx := ctx) hs hit
    rw [rel.outer] at beginEq
    have hb : first.span.start ≤ span.stop.val := lo.trans (beginEq.ge.trans rel.bounds.1)
    have mode := hm.trans (congrArg specMode more.1.symm)
    obtain ⟨v, hm, eq⟩ := modifiers
    have resolved : full.resolveOptionalItems (specSource src) (full.decode (specSource src)
        u.nodes.val) (some items) = some (some types.items) :=
      Option.map_eq_some_iff.mpr ⟨types.items, rel.inner.2, rfl⟩
    have ready : Ready src s u { head with type_parameters := some items } ctx first mods
        (some types) span.stop (tr.append last) :=
      ⟨mode, hc, h, h32, ih, saved, grow, start, ⟨v, arrow.optional_grow hm more.2.2.1, eq⟩,
        resolved, ⟨hb, rel.bound⟩, by simp [ht, tokens, Initial.Derivation.append]⟩
    rw [hit, rel.cursor, bind_hit, Full.prependReply_append]
    simp only [driver.resume, resume]
    exact after_types_spec head items ready

end seedbed_typescript.parser.driver.paren_arrow
