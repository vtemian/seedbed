import Proofs.TypeScript.Parser.DriverJsxCommon
import Proofs.TypeScript.Parser.DriverParenPublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_box

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

abbrev Dots := Option (Option Full.Node)

def Tag.Valid (src : Source) (s : full.Parser) (m : Tag) (dots : Dots) : Prop :=
  match m, dots with
  | .None, none => True
  | .Attribute, some none => True
  | .Child id, some (some value) => full.Means src s id value
  | _, _ => False

theorem Tag.Valid.grow {src : Source} {s t : full.Parser} {m : Tag} {dots : Dots}
    (h : Tag.Valid src s m dots) (ext : full.Extends s t) : Tag.Valid src t m dots := by
  rcases dots with _ | (_ | v) <;> cases m <;>
    first | exact h | exact full.Means.grow h ext.2.2.1

def doneKind (m : Tag) (item : full.NodeId) : full.Kind :=
  match m with
  | .None => .JsxExpression none (some item)
  | .Attribute => .JsxSpreadAttribute item
  | .Child id => .JsxExpression (some id) (some item)

def built (ctx : Initial.Context) (start : Nat) (dots : Dots) (value : Full.Node)
    (stop : Nat) : Full.Node :=
  match dots with
  | some none => Full.jsxSpreadNode ctx start stop value
  | some (some id) => Full.jsxBoxNode ctx start stop (some id) (some value)
  | none => Full.jsxBoxNode ctx start stop none (some value)

def ResultAt (src : Slice U8) (head : Head) (ctx : Initial.Context) (dots : Dots) :
    Initial.Reply Full.Node :=
  let call := Run src head.q.depth.val
  match dots with
  | none => Full.jsxContainerRead (specSource src) ctx call head.start.val head.q.pos.val
  | some value => Full.jsxSpreadFinish (specSource src) ctx call head.start.val value head.q.pos.val

private theorem close_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (tr : Initial.Derivation) (pos : Usize) (kind : full.Kind)
    (build : Nat → Full.Node) (hm : ctx.mode = specMode t.mode) (wide : U32.max < Usize.max)
    (ext : full.Extends s t) (seen : Trace s t tr)
    (decode : ∀ (u : full.Parser) (stop : Usize), full.Extends t u → pos.val ≤ stop.val →
      stop.val ≤ (specSource src).length →
      full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
        ⟨⟨head.start, stop⟩, head.q.context, kind⟩ = some (build stop.val)) :
    close src t head pos kind ⦃ next u => jsx.Goal src s head.q.depth.val
      (Initial.prependReply tr (Full.jsxBoxClose (specSource src) ctx pos.val build)) next u ⦄ := by
  unfold close Full.jsxBoxClose
  apply WP.spec_bind (import_token.take_spec src t pos .RightBrace .Required ctx hm ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, reply⟩
  have grow := ext.trans more
  simp only [import_token.Mode.read, show specTokenKind .RightBrace = .rightBrace by rfl] at reply
  cases r with
  | Err e =>
    simp [failed]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.import_required_noMiss reply.2)
    case TooLarge => exact reply
    all_goals rw [reply]; rfl
  | Ok sp =>
    obtain ⟨right, _, last, hit, ⟨span, rfl, _, lo, hi⟩, tokens⟩ := reply
    refine publish_node wide grow (concat seen tokens) (decode u sp.stop more lo hi) ?_
    simp [hit, span, Initial.bindReply, Initial.prependReply, Initial.Derivation.append, specSpan]

private theorem finish_ok (src : Slice U8) (s : full.Parser) (head : Head)
    (x : dispatch.Value) (p : cursor.Read) (read : cursor.unpack x = ok (some p)) :
    finish src s head (.Ok x) = close src s head p.stop (doneKind head.marker p.node.id) := by
  obtain ⟨saved, start, q, m⟩ := head
  cases m <;> simp only [finish, read, Std.bind_ok, doneKind] <;> rfl

theorem request_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (first : Initial.Derivation) (dots : Dots) (hm : ctx.mode = specMode t.mode)
    (hc : head.q.context = full.project ctx) (h : s.log.Valid) (wide : U32.max < Usize.max)
    (ih : Children src head.q.depth.val) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (seen : Trace s t first)
    (low : head.start.val ≤ head.q.pos.val)
    (valid : Tag.Valid (specSource src) t head.marker dots) :
    jsx.Goal src s head.q.depth.val (Initial.prependReply first (ResultAt src head ctx dots))
      (.Call (.Node .Expression) { head.q with context := full.project (ctx.enter (.jsx .expression)) }
        (.Jsx (.Container head))) t := by
  let inner := ctx.enter (.jsx .expression)
  let q := { head.q with context := full.project inner }
  apply Delivers.call (Nat.lt_succ_self _) (ih t q (.Node .Expression) inner rfl hm rfl ext.2.1)
  intro r u post
  change cursorPost src head.q.pos.val t
    (Full.jsxInner (Run src head.q.depth.val) ctx head.q.pos.val) r u at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  simp only [resume, resume_jsx]
  cases r with
  | Err err =>
    simp only [finish]
    cases err with
    | Pending target =>
      rw [saved]
      apply pending_node h grow
      cases dots <;> simp [ResultAt, Full.jsxContainerRead, Full.jsxSpreadFinish,
        Full.jsxSpreadRead, Full.recoverExpression, reply.2, Initial.choiceReply,
        Initial.prependReply, Initial.optReply, Initial.bindReply]
    | Parse e =>
      cases e
      case Miss =>
        cases dots with
        | none =>
          have marker : head.marker = .None := by
            cases e : head.marker <;> rw [e] at valid <;> contradiction
          rw [marker, ResultAt, Full.jsxContainerRead, reply.2]
          simp only [Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
          apply close_spec src s u head ctx _ _ _ _ mode wide grow
          · simp [Trace, reply.1, seen, Initial.Derivation.append]
          · intro out stop _ lo hi
            have hb : head.start.val ≤ stop.val ∧ stop.val ≤ (specSource src).length :=
              ⟨low.trans lo, hi⟩
            rw [full.decodeNode, ite_eq_left hb]
            simp [hc, full.fullFlags_project, Full.jsxBoxNode, Full.Node.inContext,
              full.resolveOptional, specSpan]
        | some d =>
          have skip : head.marker ≠ .None := by intro eq; rw [eq] at valid; contradiction
          cases e : head.marker <;> try contradiction
          all_goals
            apply missing (ctx := inner) mode grow
            rw [ResultAt, Full.jsxSpreadFinish, Full.jsxSpreadRead, Full.recoverExpression,
              reply.2, Initial.choiceReply]
            rw [missing_bind]
            rfl
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals
        cases dots <;> simp only [ResultAt, Full.jsxContainerRead, Full.jsxSpreadFinish,
          Full.jsxSpreadRead, Full.recoverExpression] <;> rw [reply] <;> rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := reply
    obtain ⟨p, read, good⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have order := low.trans (good.lo.trans good.gap)
    rw [finish_ok src u head x p read]
    rw [good.end_eq] at hit
    have result := close_spec src s u head ctx (first.append tr) p.stop (doneKind head.marker p.node.id)
      (built ctx head.start.val dots v) mode wide grow (concat seen tokens)
    have dec : ∀ (out : full.Parser) (stop : Usize), full.Extends u out → p.stop.val ≤ stop.val →
        stop.val ≤ (specSource src).length →
        full.decodeNode (specSource src) (full.decode (specSource src) out.nodes.val)
          ⟨⟨head.start, stop⟩, head.q.context, doneKind head.marker p.node.id⟩ =
          some (built ctx head.start.val dots v stop.val) := by
      intro out stop after lo hi
      have hb : head.start.val ≤ stop.val ∧ stop.val ≤ (specSource src).length :=
        ⟨order.trans lo, hi⟩
      have means := (good.node_rel.grow after).2.2
      have key := valid.grow (more.trans after)
      unfold full.Means at means
      rw [full.decodeNode, ite_eq_left hb]
      rcases dots with _ | (_ | marker) <;> cases e : head.marker <;> rw [e] at key <;>
        simp only [Tag.Valid, full.Means] at key
      all_goals
        simp [doneKind, built, hc, full.fullFlags_project, Full.jsxBoxNode,
          Full.jsxSpreadNode, Full.Node.inContext, full.resolveOptional, specSpan, means, key]
    specialize result dec
    rcases dots with _ | (_ | marker) <;>
      simpa only [ResultAt, Full.jsxContainerRead, Full.jsxSpreadFinish, Full.jsxSpreadRead,
        Full.recoverExpression, hit, Initial.choiceReply, Initial.optReply, Full.import_bind_hit,
        Full.prependReply_append] using! result

end seedbed_typescript.parser.driver.jsx_box
