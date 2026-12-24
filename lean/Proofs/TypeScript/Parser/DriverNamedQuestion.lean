import Proofs.TypeScript.Parser.DriverNamedSelect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_signature

open Spec.TypeScript
open signature (calls prepend_pure prepend_bind)

theorem question_spec {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
    {key : Full.Node} {first : Initial.Derivation} (h : Ready src s t head ctx key none first) :
    question src t head ⦃ next u => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.namedAfterKey src.spec
        ctx head.q.pos.val (calls src head.q.depth) key))) next u ⦄ := by
  unfold question Full.namedAfterKey Full.namedQuestion
  apply WP.spec_bind (reader.scan_doc_spec src head.q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.q.pos.val .normal =
        .ok (specToken x) := hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show specTokenKind x.kind = (specToken x).kind by rfl,
      show specTokenKind .Question = .question by rfl]
    by_cases op : (specToken x).kind = .question
    case neg =>
      simp only [ite_eq_right op, ↓reduceIte, prepend_pure, Full.namedAfterQuestion, scan]
      apply WP.spec_bind (select_spec h x.kind)
      intro k go
      rw [WP.spec_ok]
      exact go
    have advance := reader.scan_progress scan (by rw [op]; decide)
    simp only [ite_eq_left op, Bool.false_eq_true, ↓reduceIte, prepend_bind]
    have decode : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
        ⟨x.span, head.q.context, .QuestionToken⟩ =
        some (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil) := by
      rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (x := x) scan), h.context]
      rfl
    step with primary.record_spec (x := x) (marks := []) h.ext.2.1 h.width decode rfl as ⟨r, u, answer⟩
    obtain ⟨more, post⟩ := answer
    have grow := h.ext.trans more
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case TooLarge => exact post
      case Miss => cases post.2
      all_goals cases post
    | Ok marker =>
      obtain ⟨_, _, _, hit, questionRel, recorded⟩ := post
      cases hit
      have cursor : (specToken x).span.stop = marker.span.stop.val := questionRel.1
      rw [cursor] at advance
      let after : Head := { head.advance marker.span.stop with question := some marker.id }
      let last : Initial.Derivation :=
        ⟨[specToken x], [⟨.named_signature, "optional", head.q.pos.val, marker.span.stop.val⟩]⟩
      have mode := h.mode.trans (congrArg specMode more.1.symm)
      have marked : Ready src s u after ctx key
          (some (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil)) (first.append last) :=
        ⟨mode, h.context, h.valid, h.width, h.children, h.saved, grow, h.rel.grow more,
          Option.map_eq_some_iff.mpr ⟨_, questionRel.2.2, rfl⟩, h.lo.trans advance.1.le,
          by simp [recorded, h.tokens, last, Initial.Derivation.append]⟩
      rw [cursor, Full.namedAfterQuestion]
      apply WP.spec_bind (reader.scan_doc_spec src marker.span.stop .Normal u.mode)
      intro peek hp
      simp only [specGoal, ← mode] at hp
      rw [← hp]
      cases peek with
      | Err =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨grow, rfl⟩
      | Ok y =>
        apply WP.spec_bind (select_spec marked y.kind)
        intro k go
        rw [WP.spec_ok]
        exact go

end seedbed_typescript.parser.driver.named_signature
