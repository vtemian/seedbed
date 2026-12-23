import Proofs.TypeScript.Parser.DriverArrowRecord
import Proofs.TypeScript.Parser.DriverParenBody
import Spec.TypeScript.Full.ArrayItemsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.paren_arrow

open Spec.TypeScript

abbrev calls (src : Slice U8) (head : Head) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val

abbrev afterHead (src : Slice U8) (ctx : Initial.Context) (head : Head) :=
  Full.parenAfterHead (specSource src) ctx head.lead.q.pos.val (calls src head)
    head.lead.is_async head.lead.definite

structure Ready (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (first : Token) (mods : Option (Initial.Items Full.Node)) (types : Option Full.Delimited)
    (pos : Usize) (tr : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.lead.q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.lead.q.depth.val
  saved : head.lead.saved = s.log.live
  ext : full.Extends s t
  start : head.start.val = first.span.start
  modifiers : ∃ value, full.resolveOptional (full.decode (specSource src) t.nodes.val)
    head.modifier = some value ∧ value.map (Full.arrowSingleton head.lead.q.pos.val) = mods
  resolvedTypes : full.resolveOptionalItems (specSource src) (full.decode (specSource src) t.nodes.val)
    head.type_parameters = some (types.map Full.Delimited.items)
  bounds : first.span.start ≤ pos.val ∧ pos.val ≤ (specSource src).length
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
    {first : Token} {mods : Option (Initial.Items Full.Node)} {types : Option Full.Delimited}
    {pos : Usize} {tr : Initial.Derivation} {ps : Full.Delimited} {params : full.Items}

theorem Ready.advance {next : Usize} {last : Initial.Derivation}
    (ready : Ready src s t head ctx first mods types pos tr) (more : full.Extends t u)
    (bounds : pos.val ≤ next.val ∧ next.val ≤ (specSource src).length)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ last.tokens) :
    Ready src s u head ctx first mods types next (tr.append last) := by
  obtain ⟨v, hm, eq⟩ := ready.modifiers
  exact ⟨by rw [more.1, ready.mode], ready.context, ready.valid, ready.wide, ready.children,
    ready.saved, ready.ext.trans more, ready.start, ⟨v, arrow.optional_grow hm more.2.2.1, eq⟩,
    full.resolveOptionalItems_grow ready.resolvedTypes more.2.2.1, ⟨ready.bounds.1.trans bounds.1, bounds.2⟩,
    by simp [tokens, ready.tokens, Initial.Derivation.append]⟩

theorem bind_hit {α β : Type} (x : α) (p : Nat) (trace : Initial.Derivation)
    (next : α → Nat → Initial.Reply β) :
    Initial.bindReply (.hit x p trace) next = Initial.prependReply trace (next x p) := by
  cases eq : next x p <;> simp [Initial.bindReply, eq, Initial.prependReply]

theorem marker_spec {result : Option full.NodeId} {ty : Option Full.Node}
    (ready : Ready src s t head ctx first mods types pos tr)
    (items : full.ItemsRel (specSource src) t params ps.items params.span.stop.val)
    (ann : full.resolveOptional (full.decode (specSource src) t.nodes.val) result = some ty) :
    marker src t head params (result, pos) ⦃ next u =>
      Delivers src (head.lead.q.depth.val + 1) (cursorPost src first.span.start s (afterHead src ctx head
        (Initial.prependReply tr (Initial.bindReply (Full.requiredArrow (specSource src) ctx pos.val)
          (fun x stop => .hit ⟨first.span.start, mods, types, ps.items, ty, x⟩ stop {}))))) next u ⦄ := by
  simp only [marker, Full.requiredArrow]
  step as ⟨r, hs⟩
  simp only [specGoal, ← ready.mode] at hs
  rw [← hs]
  cases r with
  | Err e =>
    simp only [specScan, Initial.bindReply, Initial.prependReply]
    exact reject_spec ready.valid ready.ext ready.saved rfl
  | Ok x =>
    have bounds := primary.scanned_bounds (x := x) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Arrow = .arrow by rfl]
    by_cases hk : specTokenKind x.kind = .arrow
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, Initial.bindReply, Initial.prependReply]
      exact reject_spec ready.valid ready.ext ready.saved rfl
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, Initial.bindReply,
      Initial.prependReply, ready.context]
    let m := Full.Node.inContext ctx (specSpan x.span) .equalsGreaterThanToken .nil
    have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
        ⟨x.span, full.project ctx, .EqualsGreaterThanToken⟩ = some m := by
      rw [full.decodeNode, ite_eq_left bounds]
      rfl
    step with arrow.record_at (x := x) ready.ext.2.1 ready.wide decode rfl
      as ⟨read, u, more, output⟩
    rcases output with ⟨rfl, size⟩ | ⟨p, rfl, rel, tokens⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ready.ext.trans more, size⟩
    have progress : pos.val ≤ x.span.stop.val := (Initial.scan_valid hs.symm).1.1.bounds.1
    have stop : x.span.stop.val = p.span.stop.val := rel.1
    have mode : ctx.mode = specMode u.mode := by rw [more.1, ready.mode]
    obtain ⟨v, hm, eq⟩ := ready.modifiers
    let a : Full.ArrowHead := ⟨first.span.start, mods, types, ps.items, ty, specToken x⟩
    let input : Body := ⟨head, params, result, p.id, p.span.stop⟩
    let trace := tr.append ((⟨[specToken x], []⟩ : Initial.Derivation).append {})
    have fields : arrow.ParenFields (specSource src) u ctx head.start head.lead.q.pos
        head.modifier head.type_parameters params result p.id a :=
      ⟨ready.start, ⟨v, arrow.optional_grow hm more.2.2.1, eq⟩,
        full.resolveOptionalItems_grow ready.resolvedTypes more.2.2.1, items.grow more.2.2.1,
        arrow.optional_grow ann more.2.2.1, rel.2.2⟩
    have hb : a.start ≤ input.stop.val ∧ input.stop.val ≤ (specSource src).length :=
      ⟨(ready.bounds.1.trans progress).trans stop.le, stop.ge.trans bounds.2⟩
    have ht : u.log.tokens.map specToken = s.log.tokens.map specToken ++ trace.tokens := by
      simp [tokens, ready.tokens, trace, Initial.Derivation.append]
    rw [show (specToken x).span.stop = p.span.stop.val from stop]
    apply WP.spec_bind (body_spec src s u input ctx a trace mode ready.context ready.valid
      ready.wide ready.children ready.saved (ready.ext.trans more) fields hb ht)
    intro next done
    rw [WP.spec_ok]
    exact done

end seedbed_typescript.parser.driver.paren_arrow
