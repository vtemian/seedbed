import Proofs.TypeScript.Parser.DriverControlStart
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.CaseBlockRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.case_list

open Spec.TypeScript
open list (Head)

structure State (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (d start inside pos : Nat) (values : List Full.Node) (first : Initial.Derivation) : Prop where
  context : head.context = full.project ctx
  depth : head.depth.val = d
  saved : head.saved = s.log.live
  start_eq : head.start.val = start
  ext : full.Extends s t
  valid : head.Valid (specSource src) t ⟨⟨inside, pos⟩, values, false⟩
  seen : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

abbrev Goal (src : Slice U8) (s : full.Parser) (d : Nat) (first : Initial.Derivation)
    (a : Initial.Reply Full.Node) :=
  Delivers src (d + 1) (nodePost src s (Initial.prependReply first a))

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {d start inside pos : Nat} {values : List Full.Node} {first : Initial.Derivation}

def target (fallback : Bool) : rule.NodeRule :=
  if fallback then .DefaultClause else .CaseClause

def ask (head : Head) (fallback : Bool) : Step :=
  .Call (.Node (target fallback)) ⟨head.items.span.stop, head.depth, head.context⟩
    (.Statements (.CaseList head fallback))

theorem request_eq (head : Head) (fallback : Bool) :
    request head fallback = ok (ask head fallback) := by cases fallback <;> rfl

theorem State.cursor (h : State src s t head ctx d start inside pos values first) :
    pos = head.items.span.stop.val := congrArg Span.stop h.valid.rel.span

theorem State.high (h : State src s t head ctx d start inside pos values first) :
    pos ≤ (specSource src).length := h.cursor.le.trans h.valid.rel.bounds.2

theorem State.step (h : State src s t head ctx d start inside pos values first)
    (valid : s.log.Valid) (ih : Children src d) (mode : ctx.mode = specMode s.mode)
    (fallback : Bool) (miss : Initial.Reply Full.Node)
    (next : Full.Node → Nat → Initial.Reply Full.Node)
    (empty : ∀ u, State src s u head ctx d start inside pos values first →
      after_item src u head fallback (.Err (.Parse .Miss)) ⦃ k out => Goal src s d first miss k out ⦄)
    (more : ∀ u after v p tr, pos < p → State src s u after ctx d start inside p
      (values ++ [v]) (first.append tr) →
      Goal src s d (first.append tr) (next v p) (ask after false) u) :
    Goal src s d first (Full.controlStep
      (nodeRun (specSource src) d (target fallback) ctx pos) miss next) (ask head fallback) t := by
  let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
  have depth : q.depth.val = d := h.depth
  have child : Children src q.depth.val := depth.symm ▸ ih
  apply Delivers.call (Nat.lt_succ_of_le depth.le)
    (child.node (q := q) (target fallback) (by cases fallback <;> rfl)
      (mode.trans (congrArg specMode h.ext.1.symm)) h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (nodeRun (specSource src) head.depth.val (target fallback) ctx head.items.span.stop.val) at post
  rw [h.depth, ← h.cursor] at post
  obtain ⟨ext, result⟩ := post
  have grow := h.ext.trans ext
  simp only [resume, resume_statement, Goal]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_item, h.saved]
      exact pending_spec valid grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2]
        exact empty u ⟨h.context, h.depth, h.saved, h.start_eq, grow,
          h.valid.grow ext, by rw [result.1, h.seen]⟩
      all_goals
        simp only [after_item, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, tokens⟩ := result
    have progress := nodeProgress (target fallback) (by cases fallback <;> rfl) h.high hit
    simp only [after_item, hit, Full.controlStep, Full.prependReply_append]
    step with list.append_spec src u head item item.span.stop false (h.valid.grow ext) means
      (h.cursor ▸ progress.1) progress.2 as ⟨after, saved, beginAt, dep, context, _, ok⟩
    simp only [request_eq, Std.bind_ok, WP.spec_ok]
    exact more u after v _ tr progress.1
      ⟨context.trans h.context, (congrArg UScalar.val dep).trans h.depth,
        saved.trans h.saved, (congrArg UScalar.val beginAt).trans h.start_eq, grow, ok,
        by simp [tokens, h.seen, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.case_list
