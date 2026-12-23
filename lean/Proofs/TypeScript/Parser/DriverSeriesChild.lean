import Proofs.TypeScript.Parser.DriverSeriesLevel
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_series

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {depth start : Nat} {pos : Usize} {done : NReply → NReply}

theorem Ready.launch (h : Ready src s t head ctx depth start pos done) (k : rule.NodeRule)
    (phase : Phase) (plain : nodeLike k = true) (strict : Full.ranks.strict (rule.decode (.Node k)) = true)
    (result : NReply → NReply) (error : ∀ why, why ≠ .miss → result (.fail why) = .fail why)
    (miss : ∀ u, full.Extends t u → u.log.tokens = t.log.tokens →
      retry src u head phase ⦃ next out => Goal src s depth start (done (result (.fail .miss))) next out ⦄)
    (hit : ∀ (u : full.Parser) (item : cursor.Read) (v : Full.Node) (tr : Initial.Derivation),
      full.Extends t u → item.Valid (specSource src) pos.val u v item.stop.val →
      pos.val ≤ item.stop.val →
      u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens →
      accept src u head phase item ⦃ next out =>
        Goal src s depth start (done (result (.hit v item.stop.val tr))) next out ⦄) :
    Goal src s depth start (done (result (nodeRun (specSource src) depth k ctx pos.val)))
      (ask head pos k phase) t := by
  have ih : Children src (child head pos).depth.val := h.level.symm ▸ h.children
  apply Delivers.call (Nat.lt_succ_of_le h.level.le)
    (ih.cursorNode (q := child head pos) k plain h.mode h.context h.ext.2.1)
  intro answer u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) pos.val) t answer u
    (nodeRun (specSource src) head.list.depth.val k ctx pos.val) at post
  rw [h.level] at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  rw [driver.resume, resume_type]
  cases answer with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, h.saved]
      apply cursor_pending_spec h.valid grow
      rw [reply.2, error _ (by simp), h.failure]
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        exact miss u more reply.1
      all_goals
        simp only [resume, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply, error _ (by simp), h.failure]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, answer, ok, seen⟩ := reply
    have progress := nodeProgress k strict h.bound answer
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec ok progress.1.le
    rw [valid.end_eq] at progress
    rw [answer, valid.end_eq]
    simp only [resume, unpacked, Std.bind_ok]
    exact hit u item v tr more ⟨rfl, valid.node_rel, valid.lo, valid.gap, valid.bound⟩
      progress.1.le seen

theorem Ready.member_spec (h : Ready src s t head ctx depth start pos done) :
    Goal src s depth start (done (Initial.cutReply pos.val
      (head.level.spec.read (calls src depth) ctx pos.val)))
      (ask head pos head.level.child (.Member pos)) t := by
  rw [read_eq]
  apply h.launch _ _ head.level.plain head.level.strict (Initial.cutReply pos.val)
  · intro why ne
    cases why <;> first | rfl | contradiction
  · intro u more _
    simp only [retry, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext.trans more, h.failure _⟩
  · intro u item v tr more rel lo seen
    have next := h.next u item v tr more rel lo seen
    cases hp : head.list.context.type_probe <;>
      simp only [accept, hp, Bool.false_eq_true, ↓reduceIte] <;> exact next

end seedbed_typescript.parser.driver.type_series
