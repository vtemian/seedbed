import Proofs.TypeScript.Parser.DriverConditionalTypePath
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {check : Full.Node} {first tail : Initial.Derivation} {pos : Usize}

private theorem Ready.call_operand [src.Fresh] (h : Ready src s t head ctx check first tail pos)
    (phase : Phase) (k : Full.Node → Nat → Initial.Reply Full.Node)
    (after : NextProof src s t head ctx check first phase k) :
    let c := ctx.enter (scope phase)
    goal src s head first tail (Initial.bindReply (calls src head .type c pos.val) k)
      (.Call (.Node .«Type») ⟨pos, head.q.depth, full.project c⟩ (.Types (.Conditional head phase))) t := by
  intro c
  let request : full.Request := ⟨pos, head.q.depth, full.project c⟩
  have hm : c.mode = specMode t.mode := by simp only [c, Initial.Context.enter_mode, h.mode]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t request (.Node .«Type») c rfl hm rfl h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
    (calls src head .type c pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume_type, resume, h.saved]
      exact cursor_pending_spec h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume_type, resume, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ok, ht⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type) rfl h.hi hit
    obtain ⟨p, unpacked, valid⟩ := cursor.unpack_spec ok progress.1.le
    rw [valid.end_eq] at progress
    rw [hit, valid.end_eq, wrap_hit]
    simp only [driver.resume, resume_type, resume, unpacked, Std.bind_ok]
    exact after u p v _ more (h.move p.stop tr more progress.1.le progress.2 ht)
      ⟨rfl, valid.node_rel, h.base.trans valid.lo, valid.gap, valid.bound⟩

private theorem Ready.hole_spec [src.Fresh] (h : Ready src s t head ctx check first tail pos)
    (phase : Phase) (k : Full.Node → Nat → Initial.Reply Full.Node)
    (after : NextProof src s t head ctx check first phase k) :
    accept src head phase (annotation.missing t {head.q with pos}) ⦃ next u =>
      goal src s head first tail (Initial.bindReply
        (.hit (Full.Node.missingType ctx pos.val) pos.val {}) k) next u ⦄ := by
  unfold accept
  apply WP.spec_bind (annotation.missing_spec src.spec t {head.q with pos} ctx
    h.context h.ext.2.1 h.width h.hi)
  rintro ⟨next, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  have stop : pos.val = p.span.stop.val := rel.1
  have grown := h.move p.span.stop {} more stop.le (stop.ge.trans h.hi) (by simp [same])
  have done := after u ⟨p, p.span.stop⟩ (Full.Node.missingType ctx pos.val) _ more grown
    (cursor.Read.Valid.node ⟨rfl, rel.2⟩ (h.base.trans stop.le))
  rw [← stop] at done
  simp only [goal, wrap_hit]
  exact done

theorem Ready.operand_spec [src.Fresh] (h : Ready src s t head ctx check first tail pos)
    (phase : Phase) (k : Full.Node → Nat → Initial.Reply Full.Node)
    (after : NextProof src s t head ctx check first phase k) :
    accept src head phase (operand src t head phase pos) ⦃ next u =>
      goal src s head first tail (Initial.bindReply
        (Full.conditionalChild src.spec ctx (calls src head) (scope phase) pos.val) k)
        next u ⦄ := by
  have probe : head.q.context.type_probe = ctx.flags.typeProbe := by rw [h.context]; rfl
  simp only [accept, operand, Full.conditionalChild, Full.typeOperandReply,
    probe, child_eq head phase pos ctx h.context, Std.bind_ok]
  cases ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    erw [Std.bind_ok, WP.spec_ok]
    exact h.call_operand phase k after
  | true =>
    simp only [↓reduceIte, Std.bind_assoc]
    apply WP.spec_bind (reader.scan_doc_spec src pos .TypeDelimiter t.mode)
    intro item hs
    simp only [specGoal, ← h.mode] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    | Ok x =>
      simp only [specScan, annotation.boundary_eq, Std.bind_ok,
        show (specToken x).kind = specTokenKind x.kind by rfl]
      cases Full.typeOperandBoundary (specTokenKind x.kind) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        erw [Std.bind_ok, WP.spec_ok]
        exact h.call_operand phase k after
      | true =>
        simp only [↓reduceIte]
        exact h.hole_spec phase k after

end seedbed_typescript.parser.driver.conditional_type
