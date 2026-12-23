import Proofs.TypeScript.Parser.DriverAngleClose
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript
open list (Head)

abbrev element (src : Slice U8) (depth : Nat) (ctx : Initial.Context) :=
  Full.angleItem (specSource src) ctx (read src depth ctx)

abbrev rest (src : Slice U8) (depth : Nat) (site : Site) (ctx : Initial.Context)
    (start : Nat) (items : Initial.Items Full.Node) :=
  Full.commaCollect (specSource src) ctx items (element src depth ctx)
    (Full.angleClose site.site (specSource src) ctx start)

def Recur (src : Slice U8) (s : full.Parser) (depth : Nat) (site : Site)
    (ctx : Initial.Context) (fuel : Nat) : Prop :=
  ∀ (t : full.Parser) (head : Head) (items : Initial.Items Full.Node) (first : Initial.Derivation),
    Ready src s t depth ctx head items first →
    (specSource src).length - items.span.stop < fuel →
    next src t site head ⦃ k u => Goal src s depth site ctx first
      (rest src depth site ctx head.start.val items) k u ⦄

variable {src : Slice U8} {s t : full.Parser} {depth fuel : Nat} {ctx : Initial.Context}
  {head : Head} {items : Initial.Items Full.Node} {first : Initial.Derivation} {site : Site}

theorem progress : Full.ArrayProgress (specSource src) (read src depth ctx) :=
  nodeProgress .TypeArgument rfl

theorem request_spec (h : s.log.Valid) (ih : Children src depth)
    (ready : Ready src s t depth ctx head items first)
    (bound : (specSource src).length - items.span.stop < fuel + 1)
    (recur : Recur src s depth site ctx fuel)
    (eq : element src depth ctx items.span.stop = read src depth ctx items.span.stop) :
    (do let k ← request site head; ok (k, t)) ⦃ k u => Goal src s depth site ctx first
      (rest src depth site ctx head.start.val items) k u ⦄ := by
  have move : Full.ArrayProgress (specSource src) (read src depth ctx) := progress
  rw [rest, Full.commaCollect_step (Full.angleItem_progress move)]
  unfold element at eq
  rw [eq]
  let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
  have ih' : Children src q.depth.val := ready.level.symm ▸ ih
  simp only [request, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_of_le ready.level.le)
    (ih'.cursorNode (q := q) .TypeArgument rfl ready.mode ready.context ready.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) head.items.span.stop.val) t r u
    (read src head.depth.val ctx head.items.span.stop.val) at post
  rw [ready.level, ← ready.cursor] at post
  obtain ⟨more, reply⟩ := post
  have grow := ready.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_type, after_item, ready.saved, reply.2, pending]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨ok, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      refine ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, ?_⟩
      cases site <;> rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        exact finish_spec site h (ready.grow more reply.1)
      case Lexical e =>
        simp only [resume, resume_type, after_item, ready.saved]
        rw [reply]
        exact rejected_lexical site e h grow
      case SyntaxError p =>
        simp only [resume, resume_type, after_item, ready.saved]
        rw [reply]
        exact rejected_syntax site p h grow
      all_goals
        cases site <;> simp only [resume, resume_type, after_item, rejected, failed, Std.bind_ok,
            Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;>
          apply Delivers.done <;> refine ⟨grow, ?_⟩
      all_goals first | exact reply | rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, ok, tokens⟩ := reply
    have step := move ready.bound hit
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec ok step.1.le
    rw [valid.end_eq] at hit step
    rw [hit]
    simp only [resume, resume_type, after_item, unpacked, Std.bind_ok]
    have mode := ready.mode.trans (congrArg specMode more.1.symm)
    step with list.comma_at_spec src u head item.node item.stop ctx mode grow.2.1
      (ready.valid.grow more) valid.node_rel (ready.cursor ▸ step.1) valid.bound as ⟨result, out, answer⟩
    obtain ⟨advanced, post⟩ := answer
    have ext := grow.trans advanced
    cases result with
    | Err e =>
      cases e
      case Miss => exact False.elim (Full.commaAfterReply_committed post.2)
      case Lexical e =>
        simp only [ready.saved]
        rw [post]
        exact rejected_lexical site e h ext
      case SyntaxError p =>
        simp only [ready.saved]
        rw [post]
        exact rejected_syntax site p h ext
      all_goals
        cases site <;> simp only [rejected, failed, Std.bind_ok,
            Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;>
          apply Delivers.done <;> refine ⟨ext, ?_⟩
      all_goals first | exact post | rw [post]; rfl
    | Ok after =>
      obtain ⟨done, last, marks, entry, rel, log⟩ := post
      have remaining := Full.commaEntry_remaining move ready.bound bound hit entry
      have saved := ready.advance (more.trans advanced) (more := tr.append marks) rel
        (by simp [log, tokens, Initial.Derivation.append])
      rw [entry]
      simp only [Full.prependReply_append, rel.2.2.2.2.1]
      rw [← rel.2.1]
      cases done.trailingComma with
      | true =>
        simp only [↓reduceIte]
        exact recur out after done _ saved (by rw [rel.2.2.2.2.2.1]; exact remaining)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact finish_spec site h saved

end seedbed_typescript.parser.driver.angle
