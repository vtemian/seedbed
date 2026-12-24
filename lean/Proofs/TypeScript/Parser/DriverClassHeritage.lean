import Proofs.TypeScript.Parser.DriverClassMembers
import Spec.TypeScript.Full.AccessRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {header : Header} {ctx : Initial.Context}
  {v : Full.ClassLead} {pos stop : Nat} {first tr : Initial.Derivation}
  {bases : Option (Initial.Items Full.Node)}

private theorem selected {head : list.Head} {start : Nat} {values : List Full.Node}
    (valid : head.Valid (specSource src) t ⟨⟨start, pos⟩, values, false⟩) :
    Related src t (if values.isEmpty then none else some head.items)
      (Full.optionalHeritage ⟨⟨start, pos⟩, values, false⟩) := by
  cases values with
  | nil => rfl
  | cons => exact Option.map_eq_some_iff.mpr ⟨_, valid.rel.2, rfl⟩

theorem rest_spec {start : Nat} {values : List Full.Node} (fuel : Nat)
    (h : Ready src s t header ctx v pos first) {head : list.Head}
    (valid : head.Valid (specSource src) t ⟨⟨start, pos⟩, values, false⟩)
    (bound : (specSource src).length - pos < fuel) :
    request header head values.isEmpty ⦃ next => Delivers src (header.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.classHeritage (specSource src) ctx
        (calls src header.lead) v start pos values fuel))) next t ⦄ := by
  induction fuel generalizing t head pos values first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have cursor : pos = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have progress : ∀ {node p trace}, calls src header.lead .heritage_clause (Full.classScope ctx) pos =
        .hit node p trace → pos < p := by
      intro node p trace hit
      exact (Full.incremental_progress (r := .heritage_clause) rfl h.hi hit).1
    rw [Full.classHeritage, Full.decoratorRest_succ _ _ _ _ _ progress]
    simp only [request, h.context, body_context_eq, Std.bind_ok, WP.spec_ok]
    let child : full.Request := ⟨head.items.span.stop, header.lead.q.depth, full.project (Full.classScope ctx)⟩
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children t child (.Node .HeritageClause) (Full.classScope ctx) rfl h.mode rfl h.ext.2.1)
    intro r out post
    change dispatch.StagePost (NodeValue (specSource src)) t r out
      (calls src header.lead .heritage_clause (Full.classScope ctx) head.items.span.stop.val) at post
    rw [← cursor] at post
    obtain ⟨more, reply⟩ := post
    have grow := h.ext.trans more
    rw [driver.resume, resume_class, resume, after_clause.eq_def]
    cases r with
    | Err err =>
      cases err with
      | Pending target =>
        simp only [h.saved]
        exact pending_spec h.log grow (by rw [reply.2]; rfl)
      | Parse e =>
        cases e
        case Miss =>
          have current := h.move more reply.1
          have result := selected (valid.grow more)
          rw [reply.2]
          simp only [Initial.bindReply_pure]
          rw [cursor] at current result ⊢
          have ready := members_spec (pos := head.items.span.stop) current result
          change (do
            let clauses ← (if values.isEmpty then ok none else ok (some head.items))
            let k ← members src out header clauses head.items.span.stop
            ok (k, out)) ⦃ next u =>
              Delivers src (header.lead.q.depth.val + 1) (nodePost src s (Initial.prependReply first
                (Full.classMembers (specSource src) ctx head.items.span.stop.val
                  (calls src header.lead) v (Full.optionalHeritage
                    ⟨⟨start, head.items.span.stop.val⟩, values, false⟩)))) next u ⦄
          cases he : values.isEmpty <;> simp only [he, Bool.false_eq_true, ↓reduceIte,
            Std.bind_ok] at ready ⊢ <;> apply WP.spec_bind ready <;> intro k hk <;>
              rw [WP.spec_ok] <;> exact hk
        all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨node, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, seen⟩ := reply
      have advance := Full.incremental_progress (r := .heritage_clause) rfl h.hi hit
      have remaining := Full.access_remaining bound advance.1 advance.2
      have current := h.push (tr := tr) more advance.1.le advance.2 seen
      rw [hit]
      simp only [Full.bind_prepend, Full.prependReply_append]
      step with list.append_spec src out head item item.span.stop false (valid.grow more)
        means (cursor ▸ advance.1) advance.2 as ⟨after, _, _, _, _, _, ok⟩
      have recurred := recur (t := out) (head := after) (pos := item.span.stop.val)
        (values := values ++ [node]) (first := first.append tr) current ok remaining
      have nonempty : (values ++ [node]).isEmpty = false := by cases values <;> rfl
      rw [nonempty] at recurred
      apply WP.spec_bind recurred
      intro k result
      rw [WP.spec_ok]
      exact result

end seedbed_typescript.parser.driver.class_definition
