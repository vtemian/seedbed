import Proofs.TypeScript.Parser.DriverInferBound
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.infer

open Spec.TypeScript

private theorem question_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    question src mode pos = ok (Full.inferQuestion src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [question, eq, Std.bind_ok, Full.inferQuestion, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [kind_eq]
    apply congrArg (fun b : Bool => ok b)
    apply Bool.eq_iff_iff.mpr
    simp [specScan, show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Question = .question by rfl]

private theorem needs_review_eq (ctx : Initial.Context) (kw : token.Token) :
    needs_review (full.project ctx) kw =
      ok (!ctx.flags.typeProbe && ctx.flags.allowConditionalType &&
        (specToken kw).precedingLineBreak) := by
  simp only [needs_review, full.project, yield_expression.preceding_line_break_eq]
  cases ctx.flags.typeProbe <;> cases ctx.flags.allowConditionalType <;> rfl

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {keyword : Token} {ident : Full.Node} {first : Initial.Derivation}

private theorem Ready.reviewed_spec [src.Fresh] (h : Ready src s t head ctx keyword ident first)
    (kw : token.Token) (discard : Bool)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.ident.span.stop.val .normal =
      .ok (specToken kw)) (more : full.Extends t u) :
    reviewed src u head kw discard ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (answer head ctx keyword ident first
        (if discard then .hit none head.ident.span.stop.val {}
         else Full.inferBound src.spec ctx head.ident.span.stop.val
           (specToken kw) (calls src head)))) next out ⦄ := by
  rw [reviewed]
  apply WP.spec_bind (h.rewind more)
  intro log ready
  cases discard
  · exact ready.bound_spec kw hs
  · exact ready.bare_spec

private theorem Ready.review_call [src.Fresh] (h : Ready src s t head ctx keyword ident first)
    (kw : token.Token)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.ident.span.stop.val .normal =
      .ok (specToken kw)) :
    let scope := (ctx.enter .typeProbe).enter .conditionalBound
    Delivers src (head.q.depth.val + 1) (nodePost src s (answer head ctx keyword ident first
      (Full.inferAfterReview src.spec ctx head.ident.span.stop.val (specToken kw)
        (calls src head) (calls src head .type scope kw.span.stop.val))))
      (.Call (.Node .«Type») ⟨kw.span.stop, head.q.depth, full.project scope⟩
        (.Types (.Infer head (.Review kw)))) t := by
  intro scope
  let child : full.Request := ⟨kw.span.stop, head.q.depth, full.project scope⟩
  have mode : scope.mode = specMode t.mode := by simp only [scope, Initial.Context.enter_mode, h.mode]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := child) (ctx := scope) .«Type» rfl mode rfl h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec kw.span.stop.val) t r u
    (calls src head .type scope kw.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [driver.resume, resume_type, resume, h.saved]
      exact pending_spec h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume_type, resume]
      case TooLarge =>
        rw [WP.spec_ok]
        exact Delivers.done ⟨grow, reply⟩
      case Exhausted =>
        rw [WP.spec_ok, reply]
        exact Delivers.done ⟨grow, rfl⟩
      case Miss =>
        rw [reply.2]
        exact h.reviewed_spec kw false hs more
      all_goals
        rw [reply]
        exact h.reviewed_spec kw false hs more
  | Ok x =>
    obtain ⟨v, _, tr, hit, hv, _⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type) rfl
      (show kw.span.stop.val ≤ src.spec.bytes.length from (reader.scan_valid hs).1.1.bounds.2) hit
    obtain ⟨p, read, rel⟩ := cursor.unpack_spec hv progress.1.le
    rw [rel.end_eq] at hit
    have hm := h.mode.trans (congrArg specMode more.1.symm)
    simp only [driver.resume, resume_type, resume, read, hit, Full.inferAfterReview,
      question_eq src u.mode ctx p.stop hm, Std.bind_ok]
    exact h.reviewed_spec kw _ hs more

private theorem Ready.review_spec [src.Fresh] (h : Ready src s t head ctx keyword ident first)
    (kw : token.Token)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.ident.span.stop.val .normal =
      .ok (specToken kw)) :
    review src t head kw ⦃ next out => Delivers src (head.q.depth.val + 1)
      (nodePost src s (answer head ctx keyword ident first
        (Full.inferAfterReview src.spec ctx head.ident.span.stop.val (specToken kw)
          (calls src head) (Full.inferOperand src.spec (ctx.enter .typeProbe)
            kw.span.stop.val (calls src head))))) next out ⦄ := by
  simp only [review, Full.inferOperand, Full.typeOperandReply,
    show (ctx.enter .typeProbe).flags.typeProbe = true by rfl, ↓reduceIte,
    Initial.Context.enter_mode]
  apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .TypeDelimiter t.mode)
  intro item hi
  simp only [specGoal, ← h.mode] at hi
  rw [← hi]
  cases item with
  | Err => exact h.bound_spec kw hs
  | Ok x =>
    simp only [specScan, annotation.boundary_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.typeOperandBoundary (specTokenKind x.kind) with
    | true =>
      simp only [↓reduceIte, question_eq src t.mode ctx kw.span.stop h.mode, Std.bind_ok,
        Full.inferAfterReview]
      exact h.reviewed_spec kw _ hs (.refl h.ext.2.1)
    | false =>
      let q := {head.q with pos := kw.span.stop, context := {head.q.context with type_probe := true}}
      have hc : q.context = full.project (ctx.enter .typeProbe) := by
        simp only [q, h.context]
        rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [operand_eq q _ hc, Std.bind_ok, WP.spec_ok]
      exact h.review_call kw hs

theorem Ready.constraint_spec [src.Fresh] (h : Ready src s t head ctx keyword ident first) :
    constraint src t head ⦃ next out => Delivers src (head.q.depth.val + 1) (nodePost src s
      (answer head ctx keyword ident first
        (Full.inferConstraintReply src.spec ctx head.ident.span.stop.val (calls src head))))
      next out ⦄ := by
  rw [constraint, Full.inferConstraintReply]
  apply WP.spec_bind (reader.scan_doc_spec src head.ident.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok kw =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwExtends = .kwExtends by rfl]
    by_cases hk : specTokenKind kw.kind = .kwExtends
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte]
      exact h.bare_spec
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, h.context, needs_review_eq, Std.bind_ok]
    cases (!ctx.flags.typeProbe && ctx.flags.allowConditionalType &&
        (specToken kw).precedingLineBreak)
    · exact h.bound_spec kw hs.symm
    · exact h.review_spec kw hs.symm

end seedbed_typescript.parser.driver.infer
