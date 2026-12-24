import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.ClassBodyRun
import Spec.TypeScript.Full.AccessRun
import Spec.TypeScript.Full.ArrayBindingRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_body

open Spec.TypeScript

private abbrev goal (src : Slice U8) (s : full.Parser) (depth : Nat) (first : Initial.Derivation)
    (answer : Initial.Reply Full.Delimited) :=
  Delivers src (depth + 1) (relatedPost (dispatch.DelimitedValue (specSource src)) s
    (Initial.prependReply first answer))

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context}
  {head : list.Head} {depth : Nat} {first : Initial.Derivation}

private theorem close_spec {items : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode)
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    close src t head ⦃ next u => goal src s depth first
      (Full.classClose (specSource src) ctx head.start.val items head.items.span.stop.val) next u ⦄ := by
  rw [close, Full.classClose]
  apply WP.spec_bind (type_close.required_spec src t head.items.span.stop .RightBrace ctx hm ext.2.1)
  rintro ⟨r, out⟩ ⟨more, post⟩
  have grow := ext.trans more
  simp only [show specTokenKind .RightBrace = .rightBrace by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, last, hit, ⟨value, rfl, advance, bound⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, value]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, _, _, _, rfl, ⟨_, _, rfl,
      ⟨rfl, rfl, valid.lo, advance, bound, (valid.grow more).rel⟩⟩, ?_⟩
    simp [seen, ht, Initial.Derivation.append]

private theorem member_spec (fuel : Nat) (h : s.log.Valid) (ih : Children src depth)
    {inside pos : Nat} {values : List Full.Node} (hm : ctx.mode = specMode t.mode)
    (hc : head.context = full.project ctx) (hd : head.depth.val = depth)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t ⟨⟨inside, pos⟩, values, false⟩)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - pos < fuel) :
    member head ⦃ next => goal src s depth first
      (Full.classMembersRest (specSource src) ctx
        (Initial.run (Full.incremental Full.driverRules) (specSource src) depth)
        head.start.val inside pos values fuel) next t ⦄ := by
  induction fuel generalizing t head pos values first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have cursor : pos = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : pos ≤ (specSource src).length := cursor.symm ▸ valid.rel.bounds.2
    let read := Initial.run (Full.incremental Full.driverRules) (specSource src) depth
    have progress : ∀ {node p trace}, read .class_element ctx pos =
        .hit node p trace → pos < p := by
      intro node p trace hit
      exact (Full.incremental_progress (r := .class_element) rfl hi hit).1
    rw [Full.classMembersRest, Full.decoratorRest_succ _ _ _ _ _ progress, member, WP.spec_ok]
    dsimp only [read]
    let child : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
    apply Delivers.call (show child.depth.val < depth + 1 by
      rw [show child.depth = head.depth from rfl, hd]; exact Nat.lt_succ_self _)
      (ih t child (.Node .ClassElement) ctx hd hm hc ext.2.1)
    intro r out post
    change dispatch.StagePost (NodeValue (specSource src)) t r out
      (Initial.run (Full.incremental Full.driverRules) (specSource src) head.depth.val
        .class_element ctx head.items.span.stop.val) at post
    rw [← cursor, hd] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    have mode := hm.trans (congrArg specMode more.1.symm)
    simp only [driver.resume.eq_def, resume_class, after_member.eq_def]
    cases r with
    | Err err =>
      cases err with
      | Pending target =>
        simp only [saved, pending]
        apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
        rintro log ⟨ok, _, tokens⟩
        rw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss =>
          rw [reply.2]
          simp only [Initial.bindReply_pure]
          rw [cursor] at valid ⊢
          exact close_spec mode grow (valid.grow more) (by rw [reply.1, ht])
        all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨node, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, seen⟩ := reply
      have advance := Full.incremental_progress (r := .class_element) rfl hi hit
      have remaining := Full.access_remaining bound advance.1 advance.2
      rw [hit]
      simp only [Full.bind_prepend, Full.prependReply_append]
      step with list.append_spec src out head item item.span.stop false (valid.grow more)
        means (cursor ▸ advance.1) advance.2 as ⟨after, ha, start, dep, inner, _, ok⟩
      rw [← start]
      apply WP.spec_bind (recur (t := out) (head := after) (pos := item.span.stop.val)
        (values := values ++ [node]) (first := first.append tr) mode (inner.trans hc)
        (by rw [dep, hd]) (ha.trans saved) grow ok
        (by simp [seen, ht, Initial.Derivation.append]) remaining)
      intro k result
      rw [WP.spec_ok]
      exact result

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (_h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue (specSource src)) s
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .class_body ctx q.pos.val)) next t ⦄ := by
  simp only [start, trace.Trace.checkpoint, Std.bind_ok,
    Full.run_incremental_class_body (extra := Full.driverRules) _ rfl, Full.classBodyReply]
  apply WP.spec_bind (import_token.take_spec src s q.pos .LeftBrace .Token ctx hm h trivial)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftBrace = .leftBrace by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok]
    all_goals apply Delivers.tagged; apply Delivers.done; refine ⟨ext, ?_⟩
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨value, rfl, lo, _, hi⟩, seen⟩ := post
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have valid := list.Head.Valid.initial (specSource src) t s.log.live span.start q.depth
      q.context span.stop lo hi
    simp only [list.begin_eq, Std.bind_ok, hit, Full.import_bind_hit, value, specSpan]
    apply WP.spec_bind (member_spec _ h ih mode hc rfl rfl ext valid seen (Nat.lt_succ_self _))
    intro k result
    rw [WP.spec_ok]
    exact Delivers.tagged _ _ _ result

end seedbed_typescript.parser.driver.class_body
