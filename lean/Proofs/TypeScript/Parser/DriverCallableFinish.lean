import Proofs.TypeScript.Parser.DriverCallablePublish
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

structure Returning (src : reader.Input) (s t : full.Parser) (tail : Tail) (ctx : Initial.Context)
    (origin : Full.CallableOrigin) (types : Option Full.Delimited) (ps : Full.Delimited)
    (cursor : Nat) (first : Initial.Derivation) (pos : Usize) : Prop where
  mode : ctx.mode = specMode t.mode
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src tail.head.lead.q.depth.val
  saved : tail.head.lead.saved = s.log.live
  ext : full.Extends s t
  valid : tail.Valid src.spec t ctx origin types ps
  anchor : tail.head.anchor.val = origin.anchor cursor
  lo : tail.head.start.val ≤ pos.val
  hi : pos.val ≤ src.spec.bytes.length
  lower : tail.head.lead.q.pos.val ≤ pos.val
  tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed

variable {src : reader.Input} {s t u : full.Parser} {tail : Tail} {ctx : Initial.Context}
  {origin : Full.CallableOrigin} {types : Option Full.Delimited} {ps : Full.Delimited}
  {cursor : Nat} {first : Initial.Derivation} {pos : Usize}

theorem Returning.publish [src.Fresh] (h : Returning src s t tail ctx origin types ps cursor first pos)
    (anchor : Usize) (p : full.Parsed) (v : Full.Node) (last : Initial.Derivation)
    (more : full.Extends t u) (rel : full.NodeRel src.spec u p v p.span.stop.val)
    (le : pos.val ≤ p.span.stop.val)
    (tokens : trace.view u.log.entries = trace.view t.log.entries ++ last.observed) :
    publish_result u tail p ⦃ next out => Delivers src (tail.head.lead.q.depth.val + 1)
      (cursorPost src tail.head.lead.q.pos.val s (Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types
        first ps (Initial.cutReply anchor.val (.hit v p.span.stop.val last)))) next out ⦄ := by
  have ext := h.ext.trans more
  apply WP.spec_mono (publish_result_spec more.2.1 h.width (h.valid.grow more.2.2.1)
    rel (h.lo.trans le))
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, built⟩)⟩
  · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨ext.trans grow, _, _, _, rfl, Or.inl ⟨item, rfl, built⟩, ?_⟩
  have quiet : origin.owner ≠ .left_hand_side ∧ origin.owner ≠ .import_type := by
    cases origin <;> simp [Full.CallableOrigin.owner]
  simp [same, tokens, h.tokens, quiet.1, quiet.2]

theorem Returning.resume_spec [src.Fresh] (h : Returning src s t tail ctx origin types ps cursor first pos)
    (anchor : Usize) (a : Initial.Reply Full.Node) {r : Reply}
    (post : dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u a)
    (progress : ∀ {v stop tr}, a = .hit v stop tr → pos.val < stop) :
    driver.resume src u (.Callable (.Result tail anchor)) r ⦃ next out =>
      Delivers src (tail.head.lead.q.depth.val + 1) (cursorPost src tail.head.lead.q.pos.val s
        (Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types first ps
          (Initial.cutReply anchor.val a))) next out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume, h.saved]
      exact cursor_pending_spec h.log grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, last, hit, rel, tokens⟩ := reply
    obtain ⟨item, unpack, valid⟩ := driver.cursor.unpack_spec rel (progress hit).le
    rw [hit, valid.end_eq]
    simp only [driver.resume, resume, unpack, Std.bind_ok]
    apply WP.spec_bind (publish_result_spec more.2.1 h.width (h.valid.grow more.2.2.1)
      valid.node_rel (h.lo.trans valid.lo))
    rintro ⟨result, out⟩ published
    apply WP.spec_bind (driver.cursor.carry_spec published (h.lower.trans valid.lo) valid.gap valid.bound)
    rintro k ⟨bigger, same, (⟨rfl, size⟩ | ⟨x, rfl, built⟩)⟩
    · rw [WP.spec_ok]
      exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, built, ?_⟩
    have quiet : origin.owner ≠ .left_hand_side ∧ origin.owner ≠ .import_type := by
      cases origin <;> simp [Full.CallableOrigin.owner]
    simp [same, tokens, h.tokens, quiet.1, quiet.2]

theorem Returning.strict (h : Returning src s t tail ctx origin types ps cursor first pos)
    (a : Initial.Reply Full.Node) :
    Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types first ps a =
      Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types first ps
        (Initial.cutReply tail.head.anchor.val a) := by
  rw [h.anchor]
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem Returning.signature [src.Fresh] (h : Returning src s t tail ctx origin types ps cursor first pos) :
    Delivers src (tail.head.lead.q.depth.val + 1) (cursorPost src tail.head.lead.q.pos.val s
      (Full.callableFinish ctx tail.head.lead.q.pos.val cursor origin types first ps
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          tail.head.lead.q.depth.val .signature_return ctx pos.val)))
      (.Call (.Node .SignatureReturn) {tail.head.lead.q with pos}
        (.Callable (.Result tail tail.head.anchor))) t := by
  rw [h.strict]
  let q := {tail.head.lead.q with pos}
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t q (.Node .SignatureReturn) ctx rfl h.mode h.valid.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec
      tail.head.lead.q.depth.val .signature_return ctx pos.val) at post
  apply h.resume_spec tail.head.anchor _ post
  intro v stop tr hit
  exact (Full.Read.incremental_progress (r := .signature_return) rfl h.hi hit).1

end seedbed_typescript.parser.driver.callable
