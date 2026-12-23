import Proofs.TypeScript.Parser.DriverArrowRecord
import Proofs.TypeScript.Parser.DriverTupleLabel
import Proofs.TypeScript.Parser.DriverTupleOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple_label

open Spec.TypeScript

private theorem marker_spec {src : Source} (s : full.Parser) (ctx : Initial.Context)
    (tok : Option token.Token) (k : full.Kind) (node : Token → Full.Node)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : ∀ t, tok = some t → full.decodeNode src (full.decode src s.nodes.val)
      ⟨t.span, full.project ctx, k⟩ = some (node (specToken t)))
    (span : ∀ t, (node (specToken t)).span = specSpan t.span) :
    marker s (full.project ctx) tok k ⦃ r t => full.Extends s t ∧
      ((r = .Err .TooLarge ∧ (U32.max < t.nodes.val.length ∨ Usize.max ≤ t.log.slots.val.length)) ∨
        ∃ id, r = .Ok id ∧
          full.resolveOptional (full.decode src t.nodes.val) id = some ((tok.map specToken).map node) ∧
          t.log.tokens.map specToken = s.log.tokens.map specToken ++ (tok.map specToken).toList) ⦄ := by
  cases tok with
  | none =>
    rw [marker, WP.spec_ok]
    exact ⟨.refl h, Or.inr ⟨none, rfl, rfl, by simp⟩⟩
  | some x =>
    rw [marker]
    step with arrow.record_at (x := x) h h32 (decode x rfl) (span x) as ⟨r, t, ext, result⟩
    rcases result with ⟨rfl, size⟩ | ⟨p, rfl, rel, tokens⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨ext, size⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    refine ⟨ext, Or.inr ⟨some p.id, rfl, ?_, tokens⟩⟩
    have means := rel.2.2
    unfold full.Means at means
    rw [full.resolveOptional, means]
    rfl

private def dot (ctx : Initial.Context) (t : Token) :=
  Full.Node.inContext ctx t.span .dotDotDotToken .nil

private def mark (ctx : Initial.Context) (t : Token) :=
  Full.Node.inContext ctx t.span .questionToken .nil

private theorem first_pos_eq (l : Label) : first_pos l = ok (firstPos l.dots l.name) := by
  cases hl : l.dots <;> simp only [first_pos, firstPos, hl] <;> rfl

theorem prefix_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (l : Label) (valid : l.Valid (specSource src))
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    «prefix» s q l ⦃ r out => (r = .Err .TooLarge ∧ full.Extends s out ∧
      (U32.max < out.nodes.val.length ∨ Usize.max ≤ out.log.slots.val.length)) ∨
      ∃ head, r = .Ok head ∧ head.inner = {q with pos := l.colon.span.stop} ∧
        head.shape.rule = .TupleElementType ∧
        tuple.Ready src s out head ctx (l.decode.nodes ctx) (l.decode.prefix q.pos.val) ⦄ := by
  have dots : ∀ t, l.dots = some t → full.decodeNode (specSource src)
      (full.decode (specSource src) s.nodes.val) ⟨t.span, full.project ctx, .DotDotDotToken⟩ =
        some (dot ctx (specToken t)) := by
    intro t eq
    rw [full.decodeNode, ite_eq_left (valid.1 t eq)]
    rfl
  simp only [«prefix», trace.Trace.checkpoint, first_pos_eq, Std.bind_ok, hc]
  step with marker_spec s ctx l.dots .DotDotDotToken (dot ctx) h h32 dots (fun _ => rfl)
    as ⟨r, t, ext, result⟩
  rcases result with ⟨rfl, size⟩ | ⟨d, rfl, hd, td⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.bind_ok, WP.spec_ok]
    exact Or.inl ⟨rfl, ext, size⟩
  have labelToken : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      ⟨l.name.span, full.project ctx, .Identifier⟩ =
        some (Full.Node.inContext ctx (specToken l.name).span .identifier (.derived .nil)) := by
    rw [full.decodeNode, ite_eq_left valid.2.1]
    rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  step with arrow.record_at (x := l.name) ext.2.1 h32 labelToken rfl as ⟨r, u, more, result⟩
  have grow := ext.trans more
  rcases result with ⟨rfl, size⟩ | ⟨n, rfl, hn, tn⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.bind_ok, WP.spec_ok]
    exact Or.inl ⟨rfl, grow, size⟩
  have question : ∀ t, l.question = some t → full.decodeNode (specSource src)
      (full.decode (specSource src) u.nodes.val) ⟨t.span, full.project ctx, .QuestionToken⟩ =
        some (mark ctx (specToken t)) := by
    intro t eq
    rw [full.decodeNode, ite_eq_left (valid.2.2.1 t eq)]
    rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  step with marker_spec u ctx l.question .QuestionToken (mark ctx) more.2.1 h32 question (fun _ => rfl)
    as ⟨r, v, last, result⟩
  have all := grow.trans last
  rcases result with ⟨rfl, size⟩ | ⟨m, rfl, hq, tq⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.bind_ok, WP.spec_ok]
    exact Or.inl ⟨rfl, all, size⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  step with trace.Trace.trace_push_spec v.log l.colon last.2.1 as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.bind_ok, WP.spec_ok]
    exact Or.inl ⟨rfl, all, Or.inr (hmax ▸ (show v.log.live.val ≤ v.log.slots.val.length from last.2.1))⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
  let head : tuple.Head := ⟨s.log.live, {q with pos := l.colon.span.stop},
    firstPos l.dots l.name, .Named d n.id m⟩
  refine Or.inr ⟨head, ?_, rfl, rfl, hm.trans (congrArg specMode all.1.symm), hc, h, h32, ih,
    all.trans (full.Extends.append_log hv ht), rfl, valid.2.2.2, ?_, ?_⟩
  · simp only [head, hc]
  · refine ⟨arrow.optional_grow (t := v) hd (more.trans last).2.2.1,
      hn.2.2.grow last.2.2.1, hq, ?_⟩
    cases hl : l.dots <;> simp only [head, Label.decode, hl, firstPos] <;> rfl
  · intro stop
    simp [ht, tq, tn, td, Full.TupleLabel.prefix, Label.decode]

end seedbed_typescript.parser.driver.tuple_label
